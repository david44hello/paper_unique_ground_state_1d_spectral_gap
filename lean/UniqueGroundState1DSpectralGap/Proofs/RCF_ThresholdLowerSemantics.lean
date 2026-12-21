-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.RCF_ThresholdLowerEncoder

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Exact Tarski Semantics & Pure-Mathlib Completeness of `canonicalEncodeThresholdLower`

1. Exact semantic equivalence lemmas for all Section 7 code-level matrix/Choi/two-copy builders
   (`cTwoCopyLeftMarg`, `cTwoCopyRightMarg`, `cEmbedTwoWindow`, `cMeetingHamOnI`,
   `cTwoWindowSumHam`, `cEmbedCrossTermFT`, `cEmbedCrossTermTF`, `cTwoWindowCrossDiff`,
   `cTwoWindowZ`, `cStateTensorChoi`, `cExtendChannelId`, `cApplyUCPChoi`, `cIsUCPChoi`,
   `cSatisfiesEq14Zero`).
2. `canonicalEncodeThresholdLower_holds_iff`: exact Tarski-semantics iff for the 4th RCF encoder
   `canonicalEncodeThresholdLower` with cleared-denominator `(a, c, e)` thresholds. -/

/-! ### Part 1: Canonical product-index equivalences -/

/-- Canonical row-major equivalence `Fin N₁ × Fin N₂ ≃ Fin (N₁ * N₂)` sending `(a, b) ↦ a * N₂ + b`. -/
def rowMajorEquiv (N₁ N₂ : ℕ) (hN₂ : 0 < N₂) : (Fin N₁ × Fin N₂) ≃ Fin (N₁ * N₂) where
  toFun p := ⟨p.1.val * N₂ + p.2.val, by
    have h1 : p.1.val + 1 ≤ N₁ := p.1.isLt
    have h2 : p.2.val < N₂ := p.2.isLt
    calc p.1.val * N₂ + p.2.val < p.1.val * N₂ + N₂ := Nat.add_lt_add_left h2 _
      _ = (p.1.val + 1) * N₂ := (Nat.succ_mul p.1.val N₂).symm
      _ ≤ N₁ * N₂ := Nat.mul_le_mul_right N₂ h1⟩
  invFun idx :=
    (⟨idx.val / N₂, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm N₁ N₂))⟩,
     ⟨idx.val % N₂, Nat.mod_lt _ hN₂⟩)
  left_inv p := by
    apply Prod.ext <;> apply Fin.ext
    · change (p.1.val * N₂ + p.2.val) / N₂ = p.1.val
      rw [mul_comm p.1.val N₂, Nat.mul_add_div hN₂, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · change (p.1.val * N₂ + p.2.val) % N₂ = p.2.val
      rw [mul_comm p.1.val N₂, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv idx := by
    apply Fin.ext
    change (idx.val / N₂) * N₂ + idx.val % N₂ = idx.val
    rw [mul_comm (idx.val / N₂) N₂]; exact Nat.div_add_mod idx.val N₂

@[simp] theorem rowMajorEquiv_val {N₁ N₂ : ℕ} (hN₂ : 0 < N₂) (p : Fin N₁ × Fin N₂) :
    (rowMajorEquiv N₁ N₂ hN₂ p).val = p.1.val * N₂ + p.2.val := rfl

@[simp] theorem rowMajorEquiv_symm_fst_val {N₁ N₂ : ℕ} (hN₂ : 0 < N₂) (idx : Fin (N₁ * N₂)) :
    ((rowMajorEquiv N₁ N₂ hN₂).symm idx).1.val = idx.val / N₂ := rfl

@[simp] theorem rowMajorEquiv_symm_snd_val {N₁ N₂ : ℕ} (hN₂ : 0 < N₂) (idx : Fin (N₁ * N₂)) :
    ((rowMajorEquiv N₁ N₂ hN₂).symm idx).2.val = idx.val % N₂ := rfl

/-- Two-copy configuration equivalence `((Fin len → Fin d) × (Fin len → Fin d)) ≃ Fin (d^len * d^len)`. -/
def twoCopyConfigEquiv (d len : ℕ) (hd : 0 < d) :
    ((Fin len → Fin d) × (Fin len → Fin d)) ≃ Fin (d ^ len * d ^ len) :=
  (Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv).trans
    (rowMajorEquiv (d ^ len) (d ^ len) (Nat.pow_pos hd))

/-- Pack a `Fin N × Fin N` complex matrix into `Fin (2 * (N * N)) → ℝ` in row-major order. -/
def packMatVec {N : ℕ} (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℂ) : Fin (2 * (N * N)) → ℝ :=
  fun idx =>
    let flat := idx.val / 2
    let i : Fin N := ⟨flat / N, Nat.div_lt_of_lt_mul (by dsimp only [flat]; have := idx.isLt; omega)⟩
    let j : Fin N := ⟨flat % N, Nat.mod_lt _ hN⟩
    if idx.val % 2 = 0 then (M i j).re else (M i j).im

theorem evalCx_packMatVec {base N : ℕ} (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℂ)
    (env : ℕ → ℝ) (i j : Fin N) :
    evalCx (prependVec (packMatVec hN M) env)
      (cxVarAt (base + 2 * (N * N)) base (i.val * N + j.val)) = M i j := by
  have hflat : i.val * N + j.val < N * N := (rowMajorEquiv N N hN (i, j)).isLt
  rw [evalCx_cxVarAt_prepend (base := base) (N := N * N) (packMatVec hN M) env ⟨i.val * N + j.val, hflat⟩]
  apply Complex.ext <;>
  · dsimp only [packMatVec]
    have hd1 : (2 * (i.val * N + j.val)) / 2 = i.val * N + j.val := by omega
    have hd2 : (2 * (i.val * N + j.val) + 1) / 2 = i.val * N + j.val := by omega
    have hm1 : (2 * (i.val * N + j.val)) % 2 = 0 := by omega
    have hm2 : (2 * (i.val * N + j.val) + 1) % 2 = 1 := by omega
    have hq : (i.val * N + j.val) / N = i.val := by
      rw [mul_comm i.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt j.isLt, add_zero]
    have hrm : (i.val * N + j.val) % N = j.val := by
      rw [mul_comm i.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    simp [hd1, hd2, hm1, hm2, hq, hrm]

/-- Unpack `v : Fin (2 * (N * N)) → ℝ` into a `Fin N × Fin N` complex matrix. -/
def unpackMatVec {N : ℕ} (v : Fin (2 * (N * N)) → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j =>
    let flat := i.val * N + j.val
    have hflat : flat < N * N := by
      have hi : i.val + 1 ≤ N := i.isLt
      have hj : j.val < N := j.isLt
      calc i.val * N + j.val < i.val * N + N := Nat.add_lt_add_left hj _
        _ = (i.val + 1) * N := (Nat.succ_mul i.val N).symm
        _ ≤ N * N := Nat.mul_le_mul_right N hi
    ⟨v ⟨2 * flat, by omega⟩, v ⟨2 * flat + 1, by omega⟩⟩

theorem evalCx_unpackMatVec {base N : ℕ} (v : Fin (2 * (N * N)) → ℝ) (env : ℕ → ℝ) (i j : Fin N) :
    evalCx (prependVec v env) (cxVarAt (base + 2 * (N * N)) base (i.val * N + j.val)) =
      unpackMatVec v i j := by
  have hflat : i.val * N + j.val < N * N := by
    have hi : i.val + 1 ≤ N := i.isLt
    have hj : j.val < N := j.isLt
    calc i.val * N + j.val < i.val * N + N := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * N := (Nat.succ_mul i.val N).symm
      _ ≤ N * N := Nat.mul_le_mul_right N hi
  rw [evalCx_cxVarAt_prepend (base := base) (N := N * N) v env ⟨i.val * N + j.val, hflat⟩]
  rfl

/-! ### Part 2: Modular evaluation lemmas for all Section 7 code-level builders -/

theorem evalCx_cEmbedEntry_general {d len off r : ℕ} (hd : 0 < d) (hoff : off + r ≤ len)
    (env : ℕ → ℝ) (M : ℕ → ℕ → CxCode) (A : LocalObs d r)
    (hMA : ∀ i j : Fin (d ^ r), evalCx env (M i.val j.val) =
      A (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j))
    (a b : Fin (d ^ len)) :
    evalCx env (cEmbedEntry d off r M a.val b.val) =
      embedSubinterval off hoff A (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
  unfold cEmbedEntry embedSubinterval
  have hiff := finFunctionFinEquiv_outside_eq_iff hd hoff a b
  by_cases hc : a.val % d ^ off = b.val % d ^ off ∧ a.val / d ^ (off + r) = b.val / d ^ (off + r)
  · rw [if_pos (by simp [hc.1, hc.2]), if_pos (hiff.mpr hc)]
    have ha_lt : (a.val / d ^ off) % d ^ r < d ^ r := Nat.mod_lt _ (Nat.pow_pos hd)
    have hb_lt : (b.val / d ^ off) % d ^ r < d ^ r := Nat.mod_lt _ (Nat.pow_pos hd)
    rw [hMA ⟨_, ha_lt⟩ ⟨_, hb_lt⟩]
    congr 1
    · apply finFunctionFinEquiv.injective; rw [Equiv.apply_symm_apply]
      apply Fin.ext; exact (finFunctionFinEquiv_subinterval_slice hd hoff a).symm
    · apply finFunctionFinEquiv.injective; rw [Equiv.apply_symm_apply]
      apply Fin.ext; exact (finFunctionFinEquiv_subinterval_slice hd hoff b).symm
  · have hbf : (decide (a.val % d ^ off = b.val % d ^ off) &&
        decide (a.val / d ^ (off + r) = b.val / d ^ (off + r))) = false := by
      by_cases h1 : a.val % d ^ off = b.val % d ^ off
      · have h2 : a.val / d ^ (off + r) ≠ b.val / d ^ (off + r) := fun h2 => hc ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    rw [if_neg (by simp [hbf]), if_neg (fun h => hc (hiff.mp h)), evalCx_cxZero]

theorem evalCx_cMatMulEntry_general {N : ℕ} {ι : Type*} [Fintype ι] (e : ι ≃ Fin N)
    (env : ℕ → ℝ) (M1 M2 : ℕ → ℕ → CxCode) (A1 A2 : Matrix ι ι ℂ)
    (h1 : ∀ a b : Fin N, evalCx env (M1 a.val b.val) = A1 (e.symm a) (e.symm b))
    (h2 : ∀ a b : Fin N, evalCx env (M2 a.val b.val) = A2 (e.symm a) (e.symm b))
    (a b : Fin N) :
    evalCx env (cMatMulEntry N M1 M2 a.val b.val) = (A1 * A2) (e.symm a) (e.symm b) := by
  unfold cMatMulEntry
  rw [evalCx_cxSumList, List.map_map, list_map_range_sum, Matrix.mul_apply, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Function.comp_def, evalCx_cxMul, h1 a k, h2 k b]

theorem evalCx_cDensityEval_general {N : ℕ} {ι : Type*} [Fintype ι] (e : ι ≃ Fin N)
    (env : ℕ → ℝ) (Mα MA : ℕ → ℕ → CxCode) (α A : Matrix ι ι ℂ)
    (hα : ∀ a b : Fin N, evalCx env (Mα a.val b.val) = α (e.symm a) (e.symm b))
    (hA : ∀ a b : Fin N, evalCx env (MA a.val b.val) = A (e.symm a) (e.symm b)) :
    evalCx env (cDensityEval N Mα MA) = Matrix.trace (α * A) := by
  unfold cDensityEval Matrix.trace Matrix.diag
  rw [evalCx_cxSumList, List.map_flatMap]
  have hsum := list_flatMap_range_sum N (fun a b => evalCx env (cxMul (Mα a b) (MA b a)))
  simp only [List.map_map, Function.comp_def] at hsum ⊢
  rw [hsum, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.mul_apply, ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl (fun b _ => by rw [evalCx_cxMul, hα a b, hA b a])

theorem evalCx_cTwoCopyLeftMarg {d len : ℕ} (hd : 0 < d) (env : ℕ → ℝ)
    (Mη : ℕ → ℕ → CxCode) (η : TwoCopyObs d len)
    (hη : ∀ i j : Fin (d ^ len * d ^ len), evalCx env (Mη i.val j.val) =
      η ((twoCopyConfigEquiv d len hd).symm i) ((twoCopyConfigEquiv d len hd).symm j))
    (a b : Fin (d ^ len)) :
    evalCx env (cTwoCopyLeftMarg (d ^ len) Mη a.val b.val) =
      twoCopyLeftMarginal η (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
  let NI := d ^ len
  unfold cTwoCopyLeftMarg twoCopyLeftMarginal
  rw [evalCx_cxSumList, List.map_map, list_map_range_sum, ← Equiv.sum_comp finFunctionFinEquiv.symm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have h1 := hη (rowMajorEquiv NI NI (Nat.pow_pos hd) (a, c)) (rowMajorEquiv NI NI (Nat.pow_pos hd) (b, c))
  simp only [Function.comp_def, rowMajorEquiv_val] at h1 ⊢
  rw [h1]
  simp [twoCopyConfigEquiv, NI]

theorem evalCx_cTwoCopyRightMarg {d len : ℕ} (hd : 0 < d) (env : ℕ → ℝ)
    (Mη : ℕ → ℕ → CxCode) (η : TwoCopyObs d len)
    (hη : ∀ i j : Fin (d ^ len * d ^ len), evalCx env (Mη i.val j.val) =
      η ((twoCopyConfigEquiv d len hd).symm i) ((twoCopyConfigEquiv d len hd).symm j))
    (a b : Fin (d ^ len)) :
    evalCx env (cTwoCopyRightMarg (d ^ len) Mη a.val b.val) =
      twoCopyRightMarginal η (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
  let NI := d ^ len
  unfold cTwoCopyRightMarg twoCopyRightMarginal
  rw [evalCx_cxSumList, List.map_map, list_map_range_sum, ← Equiv.sum_comp finFunctionFinEquiv.symm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have h1 := hη (rowMajorEquiv NI NI (Nat.pow_pos hd) (c, a)) (rowMajorEquiv NI NI (Nat.pow_pos hd) (c, b))
  simp only [Function.comp_def, rowMajorEquiv_val] at h1 ⊢
  rw [h1]
  simp [twoCopyConfigEquiv, NI]

theorem evalCx_cMeetingHamOnI {d r m : ℕ} (hd : 0 < d) (hr : 1 ≤ r) (hrm : r ≤ m)
    (env : ℕ → ℝ) (MP : ℕ → ℕ → CxCode) (p : LocalObs d r)
    (hp : ∀ i j : Fin (d ^ r), evalCx env (MP i.val j.val) =
      p (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j))
    (a b : Fin (d ^ (m + (2 * m + 1) + m))) :
    evalCx env (cMeetingHamOnI d r m MP a.val b.val) =
      meetingHamOnI d r m hr hrm p (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
  unfold cMeetingHamOnI meetingHamOnI
  rw [evalCx_cxSumList, List.map_map, list_map_range_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact evalCx_cEmbedEntry_general hd (commOnI_bound hr hrm j) env MP p hp a b

theorem evalCx_cEmbedTwoWindow {d k m : ℕ} (hd : 0 < d) (hkm : k ≤ m)
    (env : ℕ → ℝ) (MX : ℕ → ℕ → CxCode) (X : TwoCopyObs d (2 * k + 1))
    (hX : ∀ i j : Fin (d ^ (2 * k + 1) * d ^ (2 * k + 1)), evalCx env (MX i.val j.val) =
      X ((twoCopyConfigEquiv d (2 * k + 1) hd).symm i) ((twoCopyConfigEquiv d (2 * k + 1) hd).symm j))
    (i1 i2 : Fin (d ^ (m + (2 * m + 1) + m) * d ^ (m + (2 * m + 1) + m))) :
    evalCx env (cEmbedTwoWindow d k m MX i1.val i2.val) =
      embedTwoWindow hkm X
        ((twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i1)
        ((twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i2) := by
  let lenI := m + (2 * m + 1) + m
  let NI := d ^ lenI
  let NK := d ^ (2 * k + 1)
  let pad := 2 * m - k
  have hpad : pad + (2 * k + 1) ≤ lenI := by dsimp only [pad, lenI]; omega
  let a1 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i1 |>.1
  let b1 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i1 |>.2
  let a2 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i2 |>.1
  let b2 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i2 |>.2
  have ha1 : i1.val / NI = a1.val := rfl
  have hb1 : i1.val % NI = b1.val := rfl
  have ha2 : i2.val / NI = a2.val := rfl
  have hb2 : i2.val % NI = b2.val := rfl
  have hiffA := finFunctionFinEquiv_outside_eq_iff hd hpad a1 a2
  have hiffB := finFunctionFinEquiv_outside_eq_iff hd hpad b1 b2
  have hiffBoth :
      (∀ s : Fin lenI, (s.val < pad ∨ pad + (2 * k + 1) ≤ s.val) →
        finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s ∧
        finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s) ↔
      ((a1.val % d ^ pad = a2.val % d ^ pad ∧ a1.val / d ^ (pad + (2 * k + 1)) = a2.val / d ^ (pad + (2 * k + 1))) ∧
       (b1.val % d ^ pad = b2.val % d ^ pad ∧ b1.val / d ^ (pad + (2 * k + 1)) = b2.val / d ^ (pad + (2 * k + 1)))) := by
    rw [← hiffA, ← hiffB]
    exact ⟨fun h => ⟨fun s hs => (h s hs).1, fun s hs => (h s hs).2⟩, fun ⟨h1, h2⟩ s hs => ⟨h1 s hs, h2 s hs⟩⟩
  have h1e : (twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i1 =
      (finFunctionFinEquiv.symm a1, finFunctionFinEquiv.symm b1) := rfl
  have h2e : (twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i2 =
      (finFunctionFinEquiv.symm a2, finFunctionFinEquiv.symm b2) := rfl
  rw [h1e, h2e]
  unfold cEmbedTwoWindow embedTwoWindow
  dsimp only
  change evalCx env (if (decide (a1.val % d ^ pad = a2.val % d ^ pad) &&
      decide (a1.val / d ^ (pad + (2 * k + 1)) = a2.val / d ^ (pad + (2 * k + 1))) &&
      decide (b1.val % d ^ pad = b2.val % d ^ pad) &&
      decide (b1.val / d ^ (pad + (2 * k + 1)) = b2.val / d ^ (pad + (2 * k + 1)))) = true
    then MX (((a1.val / d ^ pad) % NK) * NK + (b1.val / d ^ pad) % NK)
            (((a2.val / d ^ pad) % NK) * NK + (b2.val / d ^ pad) % NK)
    else cxZero) =
    if (∀ s : Fin lenI, (s.val < pad ∨ pad + (2 * k + 1) ≤ s.val) →
          finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s ∧
          finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s) then
      X (fun j => finFunctionFinEquiv.symm a1 ⟨pad + j.val, by omega⟩,
         fun j => finFunctionFinEquiv.symm b1 ⟨pad + j.val, by omega⟩)
        (fun j => finFunctionFinEquiv.symm a2 ⟨pad + j.val, by omega⟩,
         fun j => finFunctionFinEquiv.symm b2 ⟨pad + j.val, by omega⟩)
    else 0
  by_cases hc : (a1.val % d ^ pad = a2.val % d ^ pad ∧ a1.val / d ^ (pad + (2 * k + 1)) = a2.val / d ^ (pad + (2 * k + 1))) ∧
      (b1.val % d ^ pad = b2.val % d ^ pad ∧ b1.val / d ^ (pad + (2 * k + 1)) = b2.val / d ^ (pad + (2 * k + 1)))
  · have hbt : (decide (a1.val % d ^ pad = a2.val % d ^ pad) &&
        decide (a1.val / d ^ (pad + (2 * k + 1)) = a2.val / d ^ (pad + (2 * k + 1))) &&
        decide (b1.val % d ^ pad = b2.val % d ^ pad) &&
        decide (b1.val / d ^ (pad + (2 * k + 1)) = b2.val / d ^ (pad + (2 * k + 1)))) = true := by
      simp [hc.1.1, hc.1.2, hc.2.1, hc.2.2]
    rw [if_pos hbt, if_pos (hiffBoth.mpr hc)]
    let a1' : Fin NK := ⟨(a1.val / d ^ pad) % NK, Nat.mod_lt _ (Nat.pow_pos hd)⟩
    let b1' : Fin NK := ⟨(b1.val / d ^ pad) % NK, Nat.mod_lt _ (Nat.pow_pos hd)⟩
    let a2' : Fin NK := ⟨(a2.val / d ^ pad) % NK, Nat.mod_lt _ (Nat.pow_pos hd)⟩
    let b2' : Fin NK := ⟨(b2.val / d ^ pad) % NK, Nat.mod_lt _ (Nat.pow_pos hd)⟩
    have h1 := hX (rowMajorEquiv NK NK (Nat.pow_pos hd) (a1', b1')) (rowMajorEquiv NK NK (Nat.pow_pos hd) (a2', b2'))
    simp only [rowMajorEquiv_val] at h1
    rw [h1]
    simp only [twoCopyConfigEquiv, NK, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply]
    congr 1
    · apply Prod.ext
      · apply finFunctionFinEquiv.injective; simp only [NK, Equiv.apply_symm_apply]; apply Fin.ext
        exact (finFunctionFinEquiv_subinterval_slice hd hpad a1).symm
      · apply finFunctionFinEquiv.injective; simp only [NK, Equiv.apply_symm_apply]; apply Fin.ext
        exact (finFunctionFinEquiv_subinterval_slice hd hpad b1).symm
    · apply Prod.ext
      · apply finFunctionFinEquiv.injective; simp only [NK, Equiv.apply_symm_apply]; apply Fin.ext
        exact (finFunctionFinEquiv_subinterval_slice hd hpad a2).symm
      · apply finFunctionFinEquiv.injective; simp only [NK, Equiv.apply_symm_apply]; apply Fin.ext
        exact (finFunctionFinEquiv_subinterval_slice hd hpad b2).symm
  · have hbf : (decide (a1.val % d ^ pad = a2.val % d ^ pad) &&
        decide (a1.val / d ^ (pad + (2 * k + 1)) = a2.val / d ^ (pad + (2 * k + 1))) &&
        decide (b1.val % d ^ pad = b2.val % d ^ pad) &&
        decide (b1.val / d ^ (pad + (2 * k + 1)) = b2.val / d ^ (pad + (2 * k + 1)))) = false := by
      cases h1 : decide (a1.val % d ^ pad = a2.val % d ^ pad) <;>
        cases h2 : decide (a1.val / d ^ (pad + (2 * k + 1)) = a2.val / d ^ (pad + (2 * k + 1))) <;>
        cases h3 : decide (b1.val % d ^ pad = b2.val % d ^ pad) <;>
        cases h4 : decide (b1.val / d ^ (pad + (2 * k + 1)) = b2.val / d ^ (pad + (2 * k + 1)))
      all_goals try rfl
      exact absurd ⟨⟨of_decide_eq_true h1, of_decide_eq_true h2⟩, ⟨of_decide_eq_true h3, of_decide_eq_true h4⟩⟩ hc
    rw [if_neg (by simp [hbf]), if_neg (fun h => hc (hiffBoth.mp h)), evalCx_cxZero]

theorem evalCx_cTwoWindowSumHam {d r m : ℕ} (hd : 0 < d) (hr : 1 ≤ r) (hrm : r ≤ m)
    (env : ℕ → ℝ) (MP : ℕ → ℕ → CxCode) (p : LocalObs d r)
    (hp : ∀ i j : Fin (d ^ r), evalCx env (MP i.val j.val) =
      p (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j))
    (i1 i2 : Fin (d ^ (m + (2 * m + 1) + m) * d ^ (m + (2 * m + 1) + m))) :
    evalCx env (cTwoWindowSumHam d r m MP i1.val i2.val) =
      twoWindowSumHam d r m hr hrm p
        ((twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i1)
        ((twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i2) := by
  let lenI := m + (2 * m + 1) + m
  let NI := d ^ lenI
  let a1 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i1 |>.1
  let b1 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i1 |>.2
  let a2 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i2 |>.1
  let b2 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i2 |>.2
  have h1e : (twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i1 =
      (finFunctionFinEquiv.symm a1, finFunctionFinEquiv.symm b1) := rfl
  have h2e : (twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i2 =
      (finFunctionFinEquiv.symm a2, finFunctionFinEquiv.symm b2) := rfl
  rw [h1e, h2e]
  unfold cTwoWindowSumHam twoWindowSumHam
  rw [evalCx_cxAdd]
  have heqA : (a1.val = a2.val) ↔ (finFunctionFinEquiv.symm a1 = finFunctionFinEquiv.symm a2) :=
    ⟨fun h => congrArg finFunctionFinEquiv.symm (Fin.ext h), fun h => congrArg Fin.val (finFunctionFinEquiv.symm.injective h)⟩
  have heqB : (b1.val = b2.val) ↔ (finFunctionFinEquiv.symm b1 = finFunctionFinEquiv.symm b2) :=
    ⟨fun h => congrArg finFunctionFinEquiv.symm (Fin.ext h), fun h => congrArg Fin.val (finFunctionFinEquiv.symm.injective h)⟩
  have ha1 : i1.val / d ^ (m + (2 * m + 1) + m) = a1.val := rfl
  have hb1 : i1.val % d ^ (m + (2 * m + 1) + m) = b1.val := rfl
  have ha2 : i2.val / d ^ (m + (2 * m + 1) + m) = a2.val := rfl
  have hb2 : i2.val % d ^ (m + (2 * m + 1) + m) = b2.val := rfl
  congr 1
  · simp only [ha1, hb1, ha2, hb2]
    by_cases h : b1.val = b2.val
    · rw [if_pos (decide_eq_true h), if_pos (heqB.mp h)]
      exact evalCx_cMeetingHamOnI hd hr hrm env MP p hp a1 a2
    · rw [if_neg (by simp [h]), if_neg (mt heqB.mpr h), evalCx_cxZero]
  · simp only [ha1, hb1, ha2, hb2]
    by_cases h : a1.val = a2.val
    · rw [if_pos (decide_eq_true h), if_pos (heqA.mp h)]
      exact evalCx_cMeetingHamOnI hd hr hrm env MP p hp b1 b2
    · rw [if_neg (by simp [h]), if_neg (mt heqA.mpr h), evalCx_cxZero]

theorem evalCx_cEmbedCrossTermFT {d r m : ℕ} (hd : 0 < d) (hr : 1 ≤ r) (hrm : r ≤ m)
    (j : Fin (r - 1)) (env : ℕ → ℝ) (MP : ℕ → ℕ → CxCode) (p : LocalObs d r)
    (hp : ∀ i k : Fin (d ^ r), evalCx env (MP i.val k.val) =
      p (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm k))
    (i1 i2 : Fin (d ^ (m + (2 * m + 1) + m) * d ^ (m + (2 * m + 1) + m))) :
    evalCx env (cEmbedCrossTermFT d r m j.val MP i1.val i2.val) =
      embedCrossTerm hr hrm j false true p
        ((twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i1)
        ((twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i2) := by
  let lenI := m + (2 * m + 1) + m
  let NI := d ^ lenI
  let start := 2 * m - (r - 1) + j.val
  let L_len := 2 * m - start
  let R_len := r - L_len
  have hj := j.isLt
  have hstart_lt : start < 2 * m := by dsimp only [start]; omega
  have hL_le : L_len ≤ r := by dsimp only [L_len, start]; omega
  have hstart_L : start + L_len = 2 * m := by dsimp only [L_len, start]; omega
  have hmid_R : 2 * m + R_len = start + r := by dsimp only [R_len, L_len, start]; omega
  have hboundA : start + L_len ≤ lenI := by dsimp only [lenI]; omega
  have hboundB : 2 * m + R_len ≤ lenI := by dsimp only [lenI, R_len, L_len, start]; omega
  have hboundR : start + r ≤ lenI := by dsimp only [lenI, start]; omega
  let a1 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i1 |>.1
  let b1 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i1 |>.2
  let a2 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i2 |>.1
  let b2 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i2 |>.2
  have hiffA := finFunctionFinEquiv_outside_eq_iff hd hboundA a1 a2
  have hiffB := finFunctionFinEquiv_outside_eq_iff hd hboundB b1 b2
  rw [hstart_L] at hiffA; rw [hmid_R] at hiffB
  have hcond_iff :
      (∀ s : Fin lenI,
        ((s.val < start ∨ start + r ≤ s.val) →
          finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s ∧
          finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s) ∧
        ((start ≤ s.val ∧ s.val < start + r) →
          if (if s.val < 2 * m then false else true) then
            finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s
          else finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s)) ↔
      ((a1.val % d ^ start = a2.val % d ^ start ∧ a1.val / d ^ (2 * m) = a2.val / d ^ (2 * m)) ∧
       (b1.val % d ^ (2 * m) = b2.val % d ^ (2 * m) ∧ b1.val / d ^ (start + r) = b2.val / d ^ (start + r))) := by
    rw [← hiffA, ← hiffB]
    constructor
    · intro h
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · by_cases h1 : s.val < start ∨ start + r ≤ s.val
        · exact ((h s).1 h1).1
        · have hge : ¬ s.val < 2 * m := by omega
          simpa [hge] using (h s).2 (by omega)
      · by_cases h1 : s.val < start ∨ start + r ≤ s.val
        · exact ((h s).1 h1).2
        · have hlt : s.val < 2 * m := by omega
          simpa [hlt] using (h s).2 (by omega)
    · rintro ⟨hA, hB⟩ s
      refine ⟨fun hs => ⟨hA s (by omega), hB s (by omega)⟩, fun hs => ?_⟩
      by_cases hlt : s.val < 2 * m
      · simpa [hlt] using hB s (Or.inl hlt)
      · simpa [hlt] using hA s (Or.inr (by omega))
  have h1e : (twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i1 =
      (finFunctionFinEquiv.symm a1, finFunctionFinEquiv.symm b1) := rfl
  have h2e : (twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i2 =
      (finFunctionFinEquiv.symm a2, finFunctionFinEquiv.symm b2) := rfl
  rw [h1e, h2e]
  unfold cEmbedCrossTermFT embedCrossTerm
  dsimp only
  change evalCx env (if (decide (a1.val % d ^ start = a2.val % d ^ start) &&
      decide (a1.val / d ^ (2 * m) = a2.val / d ^ (2 * m)) &&
      decide (b1.val % d ^ (2 * m) = b2.val % d ^ (2 * m)) &&
      decide (b1.val / d ^ (start + r) = b2.val / d ^ (start + r))) = true
    then MP ((a1.val / d ^ start) % d ^ L_len + ((b1.val / d ^ (2 * m)) % d ^ R_len) * d ^ L_len)
            ((a2.val / d ^ start) % d ^ L_len + ((b2.val / d ^ (2 * m)) % d ^ R_len) * d ^ L_len)
    else cxZero) =
    if (∀ s : Fin lenI,
          ((s.val < start ∨ start + r ≤ s.val) →
            finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s ∧
            finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s) ∧
          ((start ≤ s.val ∧ s.val < start + r) →
            if (if s.val < 2 * m then false else true) then
              finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s
            else finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s)) then
      p (fun i =>
          let pos : Fin lenI := ⟨start + i.val, by have := j.isLt; have := i.isLt; omega⟩
          if (if pos.val < 2 * m then false else true) then finFunctionFinEquiv.symm b1 pos else finFunctionFinEquiv.symm a1 pos)
        (fun i =>
          let pos : Fin lenI := ⟨start + i.val, by have := j.isLt; have := i.isLt; omega⟩
          if (if pos.val < 2 * m then false else true) then finFunctionFinEquiv.symm b2 pos else finFunctionFinEquiv.symm a2 pos)
    else 0
  by_cases hc : (a1.val % d ^ start = a2.val % d ^ start ∧ a1.val / d ^ (2 * m) = a2.val / d ^ (2 * m)) ∧
      (b1.val % d ^ (2 * m) = b2.val % d ^ (2 * m) ∧ b1.val / d ^ (start + r) = b2.val / d ^ (start + r))
  · have hbt : (decide (a1.val % d ^ start = a2.val % d ^ start) &&
        decide (a1.val / d ^ (2 * m) = a2.val / d ^ (2 * m)) &&
        decide (b1.val % d ^ (2 * m) = b2.val % d ^ (2 * m)) &&
        decide (b1.val / d ^ (start + r) = b2.val / d ^ (start + r))) = true := by
      simp [hc.1.1, hc.1.2, hc.2.1, hc.2.2]
    rw [if_pos hbt, if_pos (hcond_iff.mpr hc)]
    have hs1 := finFunctionFinEquiv_crossSlice hd hL_le hboundR a1 b1
    have hs2 := finFunctionFinEquiv_crossSlice hd hL_le hboundR a2 b2
    rw [hstart_L] at hs1 hs2
    let idx1 := finFunctionFinEquiv (fun i : Fin r =>
      if i.val < L_len then finFunctionFinEquiv.symm a1 ⟨start + i.val, by omega⟩
      else finFunctionFinEquiv.symm b1 ⟨start + i.val, by omega⟩)
    let idx2 := finFunctionFinEquiv (fun i : Fin r =>
      if i.val < L_len then finFunctionFinEquiv.symm a2 ⟨start + i.val, by omega⟩
      else finFunctionFinEquiv.symm b2 ⟨start + i.val, by omega⟩)
    rw [← hs1, ← hs2, hp idx1 idx2]
    congr 1
    · dsimp only [idx1]; rw [Equiv.symm_apply_apply]; funext i
      by_cases hi : i.val < L_len
      · have hi2 : start + i.val < 2 * m := by omega
        simp [hi, hi2]
      · have hi2 : ¬ (start + i.val < 2 * m) := by omega
        simp [hi, hi2]
    · dsimp only [idx2]; rw [Equiv.symm_apply_apply]; funext i
      by_cases hi : i.val < L_len
      · have hi2 : start + i.val < 2 * m := by omega
        simp [hi, hi2]
      · have hi2 : ¬ (start + i.val < 2 * m) := by omega
        simp [hi, hi2]
  · have hbf : (decide (a1.val % d ^ start = a2.val % d ^ start) &&
        decide (a1.val / d ^ (2 * m) = a2.val / d ^ (2 * m)) &&
        decide (b1.val % d ^ (2 * m) = b2.val % d ^ (2 * m)) &&
        decide (b1.val / d ^ (start + r) = b2.val / d ^ (start + r))) = false := by
      cases h1 : decide (a1.val % d ^ start = a2.val % d ^ start) <;>
        cases h2 : decide (a1.val / d ^ (2 * m) = a2.val / d ^ (2 * m)) <;>
        cases h3 : decide (b1.val % d ^ (2 * m) = b2.val % d ^ (2 * m)) <;>
        cases h4 : decide (b1.val / d ^ (start + r) = b2.val / d ^ (start + r))
      all_goals try rfl
      exact absurd ⟨⟨of_decide_eq_true h1, of_decide_eq_true h2⟩, ⟨of_decide_eq_true h3, of_decide_eq_true h4⟩⟩ hc
    rw [if_neg (by simp [hbf]), if_neg (fun h => hc (hcond_iff.mp h)), evalCx_cxZero]

theorem evalCx_cEmbedCrossTermTF {d r m : ℕ} (hd : 0 < d) (hr : 1 ≤ r) (hrm : r ≤ m)
    (j : Fin (r - 1)) (env : ℕ → ℝ) (MP : ℕ → ℕ → CxCode) (p : LocalObs d r)
    (hp : ∀ i k : Fin (d ^ r), evalCx env (MP i.val k.val) =
      p (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm k))
    (i1 i2 : Fin (d ^ (m + (2 * m + 1) + m) * d ^ (m + (2 * m + 1) + m))) :
    evalCx env (cEmbedCrossTermTF d r m j.val MP i1.val i2.val) =
      embedCrossTerm hr hrm j true false p
        ((twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i1)
        ((twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i2) := by
  let lenI := m + (2 * m + 1) + m
  let NI := d ^ lenI
  let start := 2 * m - (r - 1) + j.val
  let L_len := 2 * m - start
  let R_len := r - L_len
  have hj := j.isLt
  have hL_le : L_len ≤ r := by dsimp only [L_len, start]; omega
  have hstart_L : start + L_len = 2 * m := by dsimp only [L_len, start]; omega
  have hmid_R : 2 * m + R_len = start + r := by dsimp only [R_len, L_len, start]; omega
  have hboundA : start + L_len ≤ lenI := by dsimp only [lenI]; omega
  have hboundB : 2 * m + R_len ≤ lenI := by dsimp only [lenI, R_len, L_len, start]; omega
  have hboundR : start + r ≤ lenI := by dsimp only [lenI, start]; omega
  let a1 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i1 |>.1
  let b1 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i1 |>.2
  let a2 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i2 |>.1
  let b2 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i2 |>.2
  have hiffB := finFunctionFinEquiv_outside_eq_iff hd hboundA b1 b2
  have hiffA := finFunctionFinEquiv_outside_eq_iff hd hboundB a1 a2
  rw [hstart_L] at hiffB; rw [hmid_R] at hiffA
  have hcond_iff :
      (∀ s : Fin lenI,
        ((s.val < start ∨ start + r ≤ s.val) →
          finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s ∧
          finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s) ∧
        ((start ≤ s.val ∧ s.val < start + r) →
          if (if s.val < 2 * m then true else false) then
            finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s
          else finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s)) ↔
      ((b1.val % d ^ start = b2.val % d ^ start ∧ b1.val / d ^ (2 * m) = b2.val / d ^ (2 * m)) ∧
       (a1.val % d ^ (2 * m) = a2.val % d ^ (2 * m) ∧ a1.val / d ^ (start + r) = a2.val / d ^ (start + r))) := by
    rw [← hiffB, ← hiffA]
    constructor
    · intro h
      refine ⟨fun s hs => ?_, fun s hs => ?_⟩
      · by_cases h1 : s.val < start ∨ start + r ≤ s.val
        · exact ((h s).1 h1).2
        · have hge : ¬ s.val < 2 * m := by omega
          simpa [hge] using (h s).2 (by omega)
      · by_cases h1 : s.val < start ∨ start + r ≤ s.val
        · exact ((h s).1 h1).1
        · have hlt : s.val < 2 * m := by omega
          simpa [hlt] using (h s).2 (by omega)
    · rintro ⟨hB, hA⟩ s
      refine ⟨fun hs => ⟨hA s (by omega), hB s (by omega)⟩, fun hs => ?_⟩
      by_cases hlt : s.val < 2 * m
      · simpa [hlt] using hA s (Or.inl hlt)
      · simpa [hlt] using hB s (Or.inr (by omega))
  have h1e : (twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i1 =
      (finFunctionFinEquiv.symm a1, finFunctionFinEquiv.symm b1) := rfl
  have h2e : (twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i2 =
      (finFunctionFinEquiv.symm a2, finFunctionFinEquiv.symm b2) := rfl
  rw [h1e, h2e]
  unfold cEmbedCrossTermTF embedCrossTerm
  dsimp only
  change evalCx env (if (decide (b1.val % d ^ start = b2.val % d ^ start) &&
      decide (b1.val / d ^ (2 * m) = b2.val / d ^ (2 * m)) &&
      decide (a1.val % d ^ (2 * m) = a2.val % d ^ (2 * m)) &&
      decide (a1.val / d ^ (start + r) = a2.val / d ^ (start + r))) = true
    then MP ((b1.val / d ^ start) % d ^ L_len + ((a1.val / d ^ (2 * m)) % d ^ R_len) * d ^ L_len)
            ((b2.val / d ^ start) % d ^ L_len + ((a2.val / d ^ (2 * m)) % d ^ R_len) * d ^ L_len)
    else cxZero) =
    if (∀ s : Fin lenI,
          ((s.val < start ∨ start + r ≤ s.val) →
            finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s ∧
            finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s) ∧
          ((start ≤ s.val ∧ s.val < start + r) →
            if (if s.val < 2 * m then true else false) then
              finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s
            else finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s)) then
      p (fun i =>
          let pos : Fin lenI := ⟨start + i.val, by have := j.isLt; have := i.isLt; omega⟩
          if (if pos.val < 2 * m then true else false) then finFunctionFinEquiv.symm b1 pos else finFunctionFinEquiv.symm a1 pos)
        (fun i =>
          let pos : Fin lenI := ⟨start + i.val, by have := j.isLt; have := i.isLt; omega⟩
          if (if pos.val < 2 * m then true else false) then finFunctionFinEquiv.symm b2 pos else finFunctionFinEquiv.symm a2 pos)
    else 0
  by_cases hc : (b1.val % d ^ start = b2.val % d ^ start ∧ b1.val / d ^ (2 * m) = b2.val / d ^ (2 * m)) ∧
      (a1.val % d ^ (2 * m) = a2.val % d ^ (2 * m) ∧ a1.val / d ^ (start + r) = a2.val / d ^ (start + r))
  · have hbt : (decide (b1.val % d ^ start = b2.val % d ^ start) &&
        decide (b1.val / d ^ (2 * m) = b2.val / d ^ (2 * m)) &&
        decide (a1.val % d ^ (2 * m) = a2.val % d ^ (2 * m)) &&
        decide (a1.val / d ^ (start + r) = a2.val / d ^ (start + r))) = true := by
      simp [hc.1.1, hc.1.2, hc.2.1, hc.2.2]
    rw [if_pos hbt, if_pos (hcond_iff.mpr hc)]
    have hs1 := finFunctionFinEquiv_crossSlice hd hL_le hboundR b1 a1
    have hs2 := finFunctionFinEquiv_crossSlice hd hL_le hboundR b2 a2
    rw [hstart_L] at hs1 hs2
    let idx1 := finFunctionFinEquiv (fun i : Fin r =>
      if i.val < L_len then finFunctionFinEquiv.symm b1 ⟨start + i.val, by omega⟩
      else finFunctionFinEquiv.symm a1 ⟨start + i.val, by omega⟩)
    let idx2 := finFunctionFinEquiv (fun i : Fin r =>
      if i.val < L_len then finFunctionFinEquiv.symm b2 ⟨start + i.val, by omega⟩
      else finFunctionFinEquiv.symm a2 ⟨start + i.val, by omega⟩)
    rw [← hs1, ← hs2, hp idx1 idx2]
    congr 1
    · dsimp only [idx1]; rw [Equiv.symm_apply_apply]; funext i
      by_cases hi : i.val < L_len
      · have hi2 : start + i.val < 2 * m := by omega
        simp [hi, hi2]
      · have hi2 : ¬ (start + i.val < 2 * m) := by omega
        simp [hi, hi2]
    · dsimp only [idx2]; rw [Equiv.symm_apply_apply]; funext i
      by_cases hi : i.val < L_len
      · have hi2 : start + i.val < 2 * m := by omega
        simp [hi, hi2]
      · have hi2 : ¬ (start + i.val < 2 * m) := by omega
        simp [hi, hi2]
  · have hbf : (decide (b1.val % d ^ start = b2.val % d ^ start) &&
        decide (b1.val / d ^ (2 * m) = b2.val / d ^ (2 * m)) &&
        decide (a1.val % d ^ (2 * m) = a2.val % d ^ (2 * m)) &&
        decide (a1.val / d ^ (start + r) = a2.val / d ^ (start + r))) = false := by
      cases h1 : decide (b1.val % d ^ start = b2.val % d ^ start) <;>
        cases h2 : decide (b1.val / d ^ (2 * m) = b2.val / d ^ (2 * m)) <;>
        cases h3 : decide (a1.val % d ^ (2 * m) = a2.val % d ^ (2 * m)) <;>
        cases h4 : decide (a1.val / d ^ (start + r) = a2.val / d ^ (start + r))
      all_goals try rfl
      exact absurd ⟨⟨of_decide_eq_true h1, of_decide_eq_true h2⟩, ⟨of_decide_eq_true h3, of_decide_eq_true h4⟩⟩ hc
    rw [if_neg (by simp [hbf]), if_neg (fun h => hc (hcond_iff.mp h)), evalCx_cxZero]

theorem evalCx_cTwoWindowCrossDiff {d r m : ℕ} (hd : 0 < d) (hr : 1 ≤ r) (hrm : r ≤ m)
    (env : ℕ → ℝ) (MP : ℕ → ℕ → CxCode) (p : LocalObs d r)
    (hp : ∀ i k : Fin (d ^ r), evalCx env (MP i.val k.val) =
      p (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm k))
    (i1 i2 : Fin (d ^ (m + (2 * m + 1) + m) * d ^ (m + (2 * m + 1) + m))) :
    evalCx env (cTwoWindowCrossDiff d r m MP i1.val i2.val) =
      twoWindowCrossDiff d r m hr hrm p
        ((twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i1)
        ((twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i2) := by
  let lenI := m + (2 * m + 1) + m
  let NI := d ^ lenI
  let a1 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i1 |>.1
  let b1 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i1 |>.2
  let a2 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i2 |>.1
  let b2 : Fin NI := (rowMajorEquiv NI NI (Nat.pow_pos hd)).symm i2 |>.2
  unfold cTwoWindowCrossDiff twoWindowCrossDiff
  rw [evalCx_cxSumList, List.map_map, list_map_range_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Function.comp_def, evalCx_cxSub, evalCx_cxAdd, Matrix.sub_apply, Matrix.add_apply]
  rw [evalCx_cEmbedCrossTermFT hd hr hrm j env MP p hp i1 i2,
      evalCx_cEmbedCrossTermTF hd hr hrm j env MP p hp i1 i2]
  have hbound : 2 * m - (r - 1) + j.val + r ≤ lenI := by have := j.isLt; dsimp only [lenI]; omega
  have hff : evalCx env (if decide (b1.val = b2.val) then cEmbedEntry d (2 * m - (r - 1) + j.val) r MP a1.val a2.val else cxZero) =
      embedCrossTerm hr hrm j false false p
        ((twoCopyConfigEquiv d lenI hd).symm i1) ((twoCopyConfigEquiv d lenI hd).symm i2) := by
    have heqB : (b1.val = b2.val) ↔ (finFunctionFinEquiv.symm b1 = finFunctionFinEquiv.symm b2) :=
      ⟨fun h => congrArg finFunctionFinEquiv.symm (Fin.ext h), fun h => congrArg Fin.val (finFunctionFinEquiv.symm.injective h)⟩
    have hmatch : embedCrossTerm hr hrm j false false p
        ((twoCopyConfigEquiv d lenI hd).symm i1) ((twoCopyConfigEquiv d lenI hd).symm i2) =
        if finFunctionFinEquiv.symm b1 = finFunctionFinEquiv.symm b2 then
          embedSubinterval (2 * m - (r - 1) + j.val) hbound p (finFunctionFinEquiv.symm a1) (finFunctionFinEquiv.symm a2)
        else 0 := by
      have h1e : ((twoCopyConfigEquiv d lenI hd).symm i1) = (finFunctionFinEquiv.symm a1, finFunctionFinEquiv.symm b1) := rfl
      have h2e : ((twoCopyConfigEquiv d lenI hd).symm i2) = (finFunctionFinEquiv.symm a2, finFunctionFinEquiv.symm b2) := rfl
      rw [h1e, h2e]
      unfold embedCrossTerm embedSubinterval
      simp only [ite_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hb : finFunctionFinEquiv.symm b1 = finFunctionFinEquiv.symm b2
      · rw [if_pos hb]
        have hc : (∀ s : Fin lenI,
            ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
              finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s ∧
              finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s) ∧
            ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + r) →
              finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s)) ↔
            (∀ s : Fin lenI, (s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
              finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s) :=
          ⟨fun h s hs => ((h s).1 hs).1, fun h s => ⟨fun hs => ⟨h s hs, congrFun hb s⟩, fun _ => congrFun hb s⟩⟩
        by_cases ha : ∀ s : Fin lenI, (s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
            finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s
        · rw [if_pos (hc.mpr ha), if_pos ha]
        · rw [if_neg (mt hc.mp ha), if_neg ha]
      · rw [if_neg hb]
        have hnot : ¬ ∀ s : Fin lenI,
            ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
              finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s ∧
              finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s) ∧
            ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + r) →
              finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s) := by
          intro hall; apply hb; funext s
          by_cases hs : s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val
          · exact ((hall s).1 hs).2
          · exact (hall s).2 (by omega)
        rw [if_neg hnot]
    rw [hmatch]
    by_cases h : b1.val = b2.val
    · rw [if_pos (decide_eq_true h), if_pos (heqB.mp h)]
      exact evalCx_cEmbedEntry_general hd hbound env MP p hp a1 a2
    · rw [if_neg (by simp [h]), if_neg (mt heqB.mpr h), evalCx_cxZero]
  have htt : evalCx env (if decide (a1.val = a2.val) then cEmbedEntry d (2 * m - (r - 1) + j.val) r MP b1.val b2.val else cxZero) =
      embedCrossTerm hr hrm j true true p
        ((twoCopyConfigEquiv d lenI hd).symm i1) ((twoCopyConfigEquiv d lenI hd).symm i2) := by
    have heqA : (a1.val = a2.val) ↔ (finFunctionFinEquiv.symm a1 = finFunctionFinEquiv.symm a2) :=
      ⟨fun h => congrArg finFunctionFinEquiv.symm (Fin.ext h), fun h => congrArg Fin.val (finFunctionFinEquiv.symm.injective h)⟩
    have hmatch : embedCrossTerm hr hrm j true true p
        ((twoCopyConfigEquiv d lenI hd).symm i1) ((twoCopyConfigEquiv d lenI hd).symm i2) =
        if finFunctionFinEquiv.symm a1 = finFunctionFinEquiv.symm a2 then
          embedSubinterval (2 * m - (r - 1) + j.val) hbound p (finFunctionFinEquiv.symm b1) (finFunctionFinEquiv.symm b2)
        else 0 := by
      have h1e : ((twoCopyConfigEquiv d lenI hd).symm i1) = (finFunctionFinEquiv.symm a1, finFunctionFinEquiv.symm b1) := rfl
      have h2e : ((twoCopyConfigEquiv d lenI hd).symm i2) = (finFunctionFinEquiv.symm a2, finFunctionFinEquiv.symm b2) := rfl
      rw [h1e, h2e]
      unfold embedCrossTerm embedSubinterval
      simp only [ite_self, ↓reduceIte]
      by_cases ha : finFunctionFinEquiv.symm a1 = finFunctionFinEquiv.symm a2
      · rw [if_pos ha]
        have hc : (∀ s : Fin lenI,
            ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
              finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s ∧
              finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s) ∧
            ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + r) →
              finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s)) ↔
            (∀ s : Fin lenI, (s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
              finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s) :=
          ⟨fun h s hs => ((h s).1 hs).2, fun h s => ⟨fun hs => ⟨congrFun ha s, h s hs⟩, fun _ => congrFun ha s⟩⟩
        by_cases hb : ∀ s : Fin lenI, (s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
            finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s
        · rw [if_pos (hc.mpr hb), if_pos hb]
        · rw [if_neg (mt hc.mp hb), if_neg hb]
      · rw [if_neg ha]
        have hnot : ¬ ∀ s : Fin lenI,
            ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
              finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s ∧
              finFunctionFinEquiv.symm b1 s = finFunctionFinEquiv.symm b2 s) ∧
            ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + r) →
              finFunctionFinEquiv.symm a1 s = finFunctionFinEquiv.symm a2 s) := by
          intro hall; apply ha; funext s
          by_cases hs : s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val
          · exact ((hall s).1 hs).1
          · exact (hall s).2 (by omega)
        rw [if_neg hnot]
    rw [hmatch]
    by_cases h : a1.val = a2.val
    · rw [if_pos (decide_eq_true h), if_pos (heqA.mp h)]
      exact evalCx_cEmbedEntry_general hd hbound env MP p hp b1 b2
    · rw [if_neg (by simp [h]), if_neg (mt heqA.mpr h), evalCx_cxZero]
  have ha1 : i1.val / d ^ (m + (2 * m + 1) + m) = a1.val := rfl
  have hb1 : i1.val % d ^ (m + (2 * m + 1) + m) = b1.val := rfl
  have ha2 : i2.val / d ^ (m + (2 * m + 1) + m) = a2.val := rfl
  have hb2 : i2.val % d ^ (m + (2 * m + 1) + m) = b2.val := rfl
  rw [ha1, hb1, ha2, hb2, hff, htt]

theorem evalCx_cTwoWindowZ {d r k m : ℕ} (hd : 0 < d) (hr : 1 ≤ r) (hrm : r ≤ m) (hkm : k ≤ m)
    (env : ℕ → ℝ) (MP MX : ℕ → ℕ → CxCode) (p : LocalObs d r) (X : TwoCopyObs d (2 * k + 1))
    (hp : ∀ i j : Fin (d ^ r), evalCx env (MP i.val j.val) =
      p (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j))
    (hX : ∀ i j : Fin (d ^ (2 * k + 1) * d ^ (2 * k + 1)), evalCx env (MX i.val j.val) =
      X ((twoCopyConfigEquiv d (2 * k + 1) hd).symm i) ((twoCopyConfigEquiv d (2 * k + 1) hd).symm j))
    (i1 i2 : Fin (d ^ (m + (2 * m + 1) + m) * d ^ (m + (2 * m + 1) + m))) :
    evalCx env (cTwoWindowZ d r k m MP MX i1.val i2.val) =
      twoWindowZ d r k m hr hrm hkm p X
        ((twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i1)
        ((twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd).symm i2) := by
  let e := twoCopyConfigEquiv d (m + (2 * m + 1) + m) hd
  unfold cTwoWindowZ twoWindowZ
  rw [evalCx_cxAdd, evalCx_cxSub,
      evalCx_cMatMulEntry_general e env _ _ _ _ (evalCx_cTwoWindowSumHam hd hr hrm env MP p hp)
        (evalCx_cEmbedTwoWindow hd hkm env MX X hX) i1 i2,
      evalCx_cMatMulEntry_general e env _ _ _ _ (evalCx_cEmbedTwoWindow hd hkm env MX X hX)
        (evalCx_cTwoWindowSumHam hd hr hrm env MP p hp) i1 i2,
      evalCx_cMatMulEntry_general e env _ _ _ _ (evalCx_cTwoWindowCrossDiff hd hr hrm env MP p hp)
        (evalCx_cEmbedTwoWindow hd hkm env MX X hX) i1 i2]
  rfl

theorem evalCx_cStateTensorChoi {d len : ℕ} (hd : 0 < d) (env : ℕ → ℝ)
    (MA MC MY : ℕ → ℕ → CxCode)
    (α : LocalObs d len) (C_ν : ChoiMatrix (Fin len → Fin d) (Fin 2)) (Y : TwoCopyObs d len)
    (hA : ∀ i j : Fin (d ^ len), evalCx env (MA i.val j.val) =
      α (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j))
    (hC : ∀ p q : Fin (2 * d ^ len), evalCx env (MC p.val q.val) =
      let eC := (Equiv.prodCongr (Equiv.refl (Fin 2)) finFunctionFinEquiv).trans (rowMajorEquiv 2 (d ^ len) (Nat.pow_pos hd))
      C_ν (eC.symm p) (eC.symm q))
    (hY : ∀ i j : Fin (d ^ len * d ^ len), evalCx env (MY i.val j.val) =
      Y ((twoCopyConfigEquiv d len hd).symm i) ((twoCopyConfigEquiv d len hd).symm j))
    (a b : Fin 2) :
    evalCx env (cStateTensorChoi (d ^ len) MA MC MY a.val b.val) =
      stateTensorChoi α C_ν Y a b := by
  let NI := d ^ len
  let eC := (Equiv.prodCongr (Equiv.refl (Fin 2)) finFunctionFinEquiv).trans (rowMajorEquiv 2 NI (Nat.pow_pos hd))
  unfold cStateTensorChoi stateTensorChoi
  rw [evalCx_cxSumList]
  have hflat : ∀ (L : List ℕ) (g : ℕ → List CxCode),
      ((L.flatMap g).map (evalCx env)).sum = (L.map (fun i => ((g i).map (evalCx env)).sum)).sum := by
    intro L g; induction L with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  rw [hflat, list_map_range_sum, ← Equiv.sum_comp finFunctionFinEquiv.symm]
  refine Finset.sum_congr rfl (fun s1 _ => ?_)
  rw [hflat, list_map_range_sum, ← Equiv.sum_comp finFunctionFinEquiv.symm]
  refine Finset.sum_congr rfl (fun t1 _ => ?_)
  rw [hflat, list_map_range_sum, ← Equiv.sum_comp finFunctionFinEquiv.symm]
  refine Finset.sum_congr rfl (fun s2 _ => ?_)
  rw [List.map_map, list_map_range_sum, ← Equiv.sum_comp finFunctionFinEquiv.symm]
  refine Finset.sum_congr rfl (fun t2 _ => ?_)
  simp only [Function.comp_def, evalCx_cxMul, hA t1 s1]
  have hC1 := hC (rowMajorEquiv 2 NI (Nat.pow_pos hd) (a, s2)) (rowMajorEquiv 2 NI (Nat.pow_pos hd) (b, t2))
  have hY1 := hY (rowMajorEquiv NI NI (Nat.pow_pos hd) (s1, s2)) (rowMajorEquiv NI NI (Nat.pow_pos hd) (t1, t2))
  simp only [rowMajorEquiv_val] at hC1 hY1
  rw [hC1, hY1]
  simp [twoCopyConfigEquiv, NI]

theorem evalCx_cExtendChannelId {d m : ℕ} (hd : 0 < d) (env : ℕ → ℝ)
    (MCT MA : ℕ → ℕ → CxCode)
    (C_T : ChoiMatrix (Fin (2 * m + 1) → Fin d) (Fin (2 * m + 1) → Fin d))
    (A : LocalObs d (m + (2 * m + 1) + m))
    (hCT : ∀ p q : Fin (d ^ (2 * m + 1) * d ^ (2 * m + 1)), evalCx env (MCT p.val q.val) =
      C_T ((twoCopyConfigEquiv d (2 * m + 1) hd).symm p) ((twoCopyConfigEquiv d (2 * m + 1) hd).symm q))
    (hA : ∀ i j : Fin (d ^ (m + (2 * m + 1) + m)), evalCx env (MA i.val j.val) =
      A (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j))
    (a b : Fin (d ^ (m + (2 * m + 1) + m))) :
    evalCx env (cExtendChannelId d m MCT MA a.val b.val) =
      extendChannelId C_T A (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
  let NJ := d ^ (2 * m + 1)
  unfold cExtendChannelId extendChannelId
  rw [evalCx_cxSumList, List.map_flatMap]
  have hsum := list_flatMap_range_sum NJ (fun mu nu =>
    evalCx env (cxMul (MCT (((a.val / d ^ m) % NJ) * NJ + mu) (((b.val / d ^ m) % NJ) * NJ + nu))
      (MA (a.val % d ^ m + mu * d ^ m + a.val / d ^ (m + (2 * m + 1)) * d ^ (m + (2 * m + 1)))
          (b.val % d ^ m + nu * d ^ m + b.val / d ^ (m + (2 * m + 1)) * d ^ (m + (2 * m + 1))))))
  simp only [List.map_map, Function.comp_def] at hsum ⊢
  rw [hsum, ← Equiv.sum_comp finFunctionFinEquiv.symm]
  refine Finset.sum_congr rfl (fun mu _ => ?_)
  rw [← Equiv.sum_comp finFunctionFinEquiv.symm]
  refine Finset.sum_congr rfl (fun nu _ => ?_)
  rw [evalCx_cxMul]
  have hmidA : (finFunctionFinEquiv (midConfig m (finFunctionFinEquiv.symm a)) : ℕ) = (a.val / d ^ m) % NJ :=
    finFunctionFinEquiv_subinterval_slice hd (by omega) a
  have hmidB : (finFunctionFinEquiv (midConfig m (finFunctionFinEquiv.symm b)) : ℕ) = (b.val / d ^ m) % NJ :=
    finFunctionFinEquiv_subinterval_slice hd (by omega) b
  have hrepA := finFunctionFinEquiv_replaceMid hd a mu
  have hrepB := finFunctionFinEquiv_replaceMid hd b nu
  let midA' := finFunctionFinEquiv (midConfig m (finFunctionFinEquiv.symm a))
  let midB' := finFunctionFinEquiv (midConfig m (finFunctionFinEquiv.symm b))
  let repA' := finFunctionFinEquiv (replaceMid m (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm mu))
  let repB' := finFunctionFinEquiv (replaceMid m (finFunctionFinEquiv.symm b) (finFunctionFinEquiv.symm nu))
  rw [← hmidA, ← hmidB, ← hrepA, ← hrepB]
  have hC1 := hCT (rowMajorEquiv NJ NJ (Nat.pow_pos hd) (midA', mu)) (rowMajorEquiv NJ NJ (Nat.pow_pos hd) (midB', nu))
  simp only [rowMajorEquiv_val] at hC1
  rw [hC1, hA repA' repB']
  simp [twoCopyConfigEquiv, midA', midB', repA', repB', NJ]

theorem evalCx_cApplyUCPChoi {Nin Nout : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (hNin : 0 < Nin) (eI : ι ≃ Fin Nin) (eK : κ ≃ Fin Nout)
    (env : ℕ → ℝ) (MC MA : ℕ → ℕ → CxCode)
    (C : ChoiMatrix ι κ) (A : Matrix ι ι ℂ)
    (hC : ∀ p q : Fin (Nout * Nin), evalCx env (MC p.val q.val) =
      let eC := (Equiv.prodCongr eK eI).trans (rowMajorEquiv Nout Nin hNin)
      C (eC.symm p) (eC.symm q))
    (hA : ∀ i j : Fin Nin, evalCx env (MA i.val j.val) = A (eI.symm i) (eI.symm j))
    (a b : Fin Nout) :
    evalCx env (cApplyUCPChoi Nin MC MA a.val b.val) = applyUCPChoi C A (eK.symm a) (eK.symm b) := by
  unfold cApplyUCPChoi applyUCPChoi
  rw [evalCx_cxSumList, List.map_flatMap]
  have hsum := list_flatMap_range_sum Nin (fun i j =>
    evalCx env (cxMul (MC (a.val * Nin + i) (b.val * Nin + j)) (MA i j)))
  simp only [List.map_map, Function.comp_def] at hsum ⊢
  rw [hsum, ← Equiv.sum_comp eI.symm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Equiv.sum_comp eI.symm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [evalCx_cxMul, hA i j]
  have hC1 := hC (rowMajorEquiv Nout Nin hNin (a, i)) (rowMajorEquiv Nout Nin hNin (b, j))
  simp only [rowMajorEquiv_val] at hC1
  rw [hC1]
  simp

theorem holdsCode_cIsUCPChoi {Nin Nout dep : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hNin : 0 < Nin) (eI : ι ≃ Fin Nin) (eK : κ ≃ Fin Nout)
    (env : ℕ → ℝ) (MC : ℕ → ℕ → ℕ → CxCode) (C : ChoiMatrix ι κ)
    (hC : ∀ p q : Fin (Nout * Nin), evalCx env (MC dep p.val q.val) =
      let eC := (Equiv.prodCongr eK eI).trans (rowMajorEquiv Nout Nin hNin)
      C (eC.symm p) (eC.symm q))
    (hshift : ∀ (v : Fin (2 * (Nout * Nin)) → ℝ) (p q : Fin (Nout * Nin)),
      evalCx (prependVec v env) (MC (dep + 2 * (Nout * Nin)) p.val q.val) = evalCx env (MC dep p.val q.val)) :
    holdsCode env (cIsUCPChoi Nin Nout dep MC) ↔ IsUCPChoi C := by
  let eC := (Equiv.prodCongr eK eI).trans (rowMajorEquiv Nout Nin hNin)
  unfold cIsUCPChoi IsUCPChoi
  rw [holdsCode_cAnd, holdsCode_cPosSemidef (Nout * Nin) dep MC env hshift, holdsCode_cAndList]
  have hM : Matrix.of (fun i j : Fin (Nout * Nin) => evalCx env (MC dep i.val j.val)) =
      Matrix.submatrix C eC.symm eC.symm := by
    ext p q; exact hC p q
  rw [hM]
  have hpsd_iff : (Matrix.submatrix C eC.symm eC.symm).PosSemidef ↔ C.PosSemidef := by
    constructor
    · intro h
      have h1 := h.submatrix eC
      have heq : Matrix.submatrix (Matrix.submatrix C eC.symm eC.symm) eC eC = C := by
        ext p q; simp
      rwa [heq] at h1
    · intro h; exact h.submatrix eC.symm
  refine and_congr hpsd_iff ?_
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · intro hall a b
    have hf := hall _ ⟨(eK a).val, (eK a).isLt, (eK b).val, (eK b).isLt, rfl⟩
    simp only [holdsCode_cAnd, holdsCode_cEq, evalTerm_cZero] at hf
    have htr : evalCx env (cxSumList ((List.range Nin).map (fun i =>
        MC dep ((eK a).val * Nin + i) ((eK b).val * Nin + i)))) = ∑ i : ι, C (a, i) (b, i) := by
      rw [evalCx_cxSumList, List.map_map, list_map_range_sum, ← Equiv.sum_comp eI.symm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hC1 := hC (rowMajorEquiv Nout Nin hNin (eK a, i)) (rowMajorEquiv Nout Nin hNin (eK b, i))
      simp only [Function.comp_def, rowMajorEquiv_val] at hC1 ⊢
      rw [hC1]; simp [eC]
    rw [← htr]
    have hre := hf.1; have him := hf.2
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, decide_true, evalTerm_cOne] at hre ⊢
      exact Complex.ext (by simpa [evalCx] using hre) (by simpa [evalCx] using him)
    · have hne : (eK a).val ≠ (eK b).val := fun h => hab (eK.injective (Fin.ext h))
      simp only [hab, ↓reduceIte, hne, decide_false, evalTerm_cZero] at hre ⊢
      exact Complex.ext (by simpa [evalCx] using hre) (by simpa [evalCx] using him)
  · intro htr f ⟨a, ha, b, hb, hf⟩
    subst hf
    have hsum : evalCx env (cxSumList ((List.range Nin).map (fun i =>
        MC dep (a * Nin + i) (b * Nin + i)))) = ∑ i : ι, C (eK.symm ⟨a, ha⟩, i) (eK.symm ⟨b, hb⟩, i) := by
      rw [evalCx_cxSumList, List.map_map, list_map_range_sum, ← Equiv.sum_comp eI.symm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hC1 := hC (rowMajorEquiv Nout Nin hNin (⟨a, ha⟩, i)) (rowMajorEquiv Nout Nin hNin (⟨b, hb⟩, i))
      simp only [Function.comp_def, rowMajorEquiv_val] at hC1 ⊢
      rw [hC1]; simp [eC]
    rw [htr (eK.symm ⟨a, ha⟩) (eK.symm ⟨b, hb⟩)] at hsum
    simp only [holdsCode_cAnd, holdsCode_cEq, evalTerm_cZero]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, decide_true, evalTerm_cOne] at hsum ⊢
      exact ⟨by have := congrArg Complex.re hsum; simpa [evalCx] using this,
             by have := congrArg Complex.im hsum; simpa [evalCx] using this⟩
    · have hne : eK.symm ⟨a, ha⟩ ≠ eK.symm ⟨b, hb⟩ := fun h => hab (congrArg Fin.val (eK.symm.injective h))
      simp only [hab, hne, ↓reduceIte, decide_false, evalTerm_cZero] at hsum ⊢
      exact ⟨by have := congrArg Complex.re hsum; simpa [evalCx] using this,
             by have := congrArg Complex.im hsum; simpa [evalCx] using this⟩

theorem holdsCode_cSatisfiesEq14Zero {d r m dep : ℕ} (hd : 0 < d) (hr : 1 ≤ r) (hrm : r ≤ m)
    (env : ℕ → ℝ) (MP MA : ℕ → ℕ → ℕ → CxCode)
    (p : LocalObs d r) (α : LocalObs d (m + (2 * m + 1) + m))
    (hP : ∀ (v : Fin (2 * (d ^ (2 * m + 1) * d ^ (2 * m + 1))) → ℝ) (i j : Fin (d ^ r)),
      evalCx (prependVec v env) (MP (dep + 2 * (d ^ (2 * m + 1) * d ^ (2 * m + 1))) i.val j.val) =
        p (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j))
    (hA : ∀ (v : Fin (2 * (d ^ (2 * m + 1) * d ^ (2 * m + 1))) → ℝ) (i j : Fin (d ^ (m + (2 * m + 1) + m))),
      evalCx (prependVec v env) (MA (dep + 2 * (d ^ (2 * m + 1) * d ^ (2 * m + 1))) i.val j.val) =
        α (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)) :
    holdsCode env (cSatisfiesEq14Zero d r m dep MP MA) ↔
      SatisfiesEq14 d r m hr hrm p α 0 := by
  let lenI := m + (2 * m + 1) + m
  let NI := d ^ lenI
  let NJ := d ^ (2 * m + 1)
  unfold cSatisfiesEq14Zero SatisfiesEq14
  rw [holdsCode_cForallN]
  have heval_E : ∀ (v : Fin (2 * (NJ * NJ)) → ℝ) (Y : LocalObs d (2 * m + 1)),
      (∀ i j : Fin NJ, evalCx (prependVec v env) (cxVarAt (dep + 2 * (NJ * NJ)) dep (i.val * NJ + j.val)) =
        Y (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)) →
      evalCx (prependVec v env)
        (cDensityEval NI (MA (dep + 2 * (NJ * NJ)))
          (cMatMulEntry NI
            (fun a b => cxConj (cEmbedEntry d m (2 * m + 1)
              (fun i j => cxVarAt (dep + 2 * (NJ * NJ)) dep (i * NJ + j)) b a))
            (fun a b => cxSub
              (cMatMulEntry NI (cMeetingHamOnI d r m (MP (dep + 2 * (NJ * NJ))))
                (cEmbedEntry d m (2 * m + 1) (fun i j => cxVarAt (dep + 2 * (NJ * NJ)) dep (i * NJ + j))) a b)
              (cMatMulEntry NI
                (cEmbedEntry d m (2 * m + 1) (fun i j => cxVarAt (dep + 2 * (NJ * NJ)) dep (i * NJ + j)))
                (cMeetingHamOnI d r m (MP (dep + 2 * (NJ * NJ)))) a b)))) =
        densityEval α ((shiftEmbed m (2 * m + 1) m Y)ᴴ * commOnI d r m hr hrm p Y) := by
    intro v Y hY
    have hye : ∀ a b : Fin NI, evalCx (prependVec v env)
        (cEmbedEntry d m (2 * m + 1) (fun i j => cxVarAt (dep + 2 * (NJ * NJ)) dep (i * NJ + j)) a.val b.val) =
        shiftEmbed m (2 * m + 1) m Y (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
      intro a b; rw [shiftEmbed_eq_embedSubinterval]
      exact evalCx_cEmbedEntry_general hd (by omega) (prependVec v env) _ Y hY a b
    have hyeH : ∀ a b : Fin NI, evalCx (prependVec v env)
        (cxConj (cEmbedEntry d m (2 * m + 1) (fun i j => cxVarAt (dep + 2 * (NJ * NJ)) dep (i * NJ + j)) b.val a.val)) =
        (shiftEmbed m (2 * m + 1) m Y)ᴴ (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
      intro a b; rw [evalCx_cxConj, hye b a]; rfl
    have hhj := evalCx_cMeetingHamOnI hd hr hrm (prependVec v env) (MP (dep + 2 * (NJ * NJ))) p (hP v)
    have hcomm : ∀ a b : Fin NI, evalCx (prependVec v env)
        (cxSub
          (cMatMulEntry NI (cMeetingHamOnI d r m (MP (dep + 2 * (NJ * NJ))))
            (cEmbedEntry d m (2 * m + 1) (fun i j => cxVarAt (dep + 2 * (NJ * NJ)) dep (i * NJ + j))) a.val b.val)
          (cMatMulEntry NI
            (cEmbedEntry d m (2 * m + 1) (fun i j => cxVarAt (dep + 2 * (NJ * NJ)) dep (i * NJ + j)))
            (cMeetingHamOnI d r m (MP (dep + 2 * (NJ * NJ)))) a.val b.val)) =
        commOnI d r m hr hrm p Y (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
      intro a b
      rw [evalCx_cxSub,
        evalCx_cMatMulEntry_general finFunctionFinEquiv (prependVec v env) _ _ _ _ hhj hye a b,
        evalCx_cMatMulEntry_general finFunctionFinEquiv (prependVec v env) _ _ _ _ hye hhj a b]
      rfl
    exact evalCx_cDensityEval_general finFunctionFinEquiv (prependVec v env) _ _ α _ (hA v)
      (evalCx_cMatMulEntry_general finFunctionFinEquiv (prependVec v env) _ _ _ _ hyeH hcomm)
  constructor
  · intro hall Y
    let MY : Matrix (Fin NJ) (Fin NJ) ℂ := fun i j => Y (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)
    let v := packMatVec (Nat.pow_pos hd) MY
    have hY : ∀ i j : Fin NJ, evalCx (prependVec v env) (cxVarAt (dep + 2 * (NJ * NJ)) dep (i.val * NJ + j.val)) =
        Y (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j =>
      evalCx_packMatVec (base := dep) (Nat.pow_pos hd) MY env i j
    have hv := hall v
    simp only [holdsCode_cAnd, holdsCode_cEq, holdsCode_cLe, evalTerm_cZero] at hv
    have hE := heval_E v Y hY
    have him : (densityEval α ((shiftEmbed m (2 * m + 1) m Y)ᴴ * commOnI d r m hr hrm p Y)).im = 0 := by
      have := congrArg Complex.im hE; simpa [evalCx] using this.symm.trans hv.1
    have hre : 0 ≤ (densityEval α ((shiftEmbed m (2 * m + 1) m Y)ᴴ * commOnI d r m hr hrm p Y)).re := by
      have := congrArg Complex.re hE; simpa [evalCx] using this.symm ▸ hv.2
    simpa only [zero_mul] using And.intro him hre
  · intro hall v
    let Y : LocalObs d (2 * m + 1) := fun σ τ => unpackMatVec v (finFunctionFinEquiv σ) (finFunctionFinEquiv τ)
    have hY : ∀ i j : Fin NJ, evalCx (prependVec v env) (cxVarAt (dep + 2 * (NJ * NJ)) dep (i.val * NJ + j.val)) =
        Y (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
      rw [evalCx_unpackMatVec (base := dep) v env i j]
      simp [Y]
    have h14 := hall Y
    simp only [zero_mul] at h14
    have hE := heval_E v Y hY
    have hE_im : evalTerm (prependVec v env)
        (cDensityEval NI (MA (dep + 2 * (NJ * NJ)))
          (cMatMulEntry NI
            (fun a b => cxConj (cEmbedEntry d m (2 * m + 1)
              (fun i j => cxVarAt (dep + 2 * (NJ * NJ)) dep (i * NJ + j)) b a))
            (fun a b => cxSub
              (cMatMulEntry NI (cMeetingHamOnI d r m (MP (dep + 2 * (NJ * NJ))))
                (cEmbedEntry d m (2 * m + 1) (fun i j => cxVarAt (dep + 2 * (NJ * NJ)) dep (i * NJ + j))) a b)
              (cMatMulEntry NI
                (cEmbedEntry d m (2 * m + 1) (fun i j => cxVarAt (dep + 2 * (NJ * NJ)) dep (i * NJ + j)))
                (cMeetingHamOnI d r m (MP (dep + 2 * (NJ * NJ)))) a b)))).2 =
        (densityEval α ((shiftEmbed m (2 * m + 1) m Y)ᴴ * commOnI d r m hr hrm p Y)).im :=
      congrArg Complex.im hE
    have hE_re : evalTerm (prependVec v env)
        (cDensityEval NI (MA (dep + 2 * (NJ * NJ)))
          (cMatMulEntry NI
            (fun a b => cxConj (cEmbedEntry d m (2 * m + 1)
              (fun i j => cxVarAt (dep + 2 * (NJ * NJ)) dep (i * NJ + j)) b a))
            (fun a b => cxSub
              (cMatMulEntry NI (cMeetingHamOnI d r m (MP (dep + 2 * (NJ * NJ))))
                (cEmbedEntry d m (2 * m + 1) (fun i j => cxVarAt (dep + 2 * (NJ * NJ)) dep (i * NJ + j))) a b)
              (cMatMulEntry NI
                (cEmbedEntry d m (2 * m + 1) (fun i j => cxVarAt (dep + 2 * (NJ * NJ)) dep (i * NJ + j)))
                (cMeetingHamOnI d r m (MP (dep + 2 * (NJ * NJ)))) a b)))).1 =
        (densityEval α ((shiftEmbed m (2 * m + 1) m Y)ᴴ * commOnI d r m hr hrm p Y)).re :=
      congrArg Complex.re hE
    simp only [holdsCode_cAnd, holdsCode_cEq, holdsCode_cLe, evalTerm_cZero]
    exact ⟨hE_im.trans h14.1, hE_re.symm ▸ h14.2⟩

/-! ### Part 3: Exact Tarski Semantics of `canonicalEncodeThresholdLower` -/

theorem canonicalEncodeThresholdLower_fst_eq {d r : ℕ} {boxes : FiniteBoxTable d r}
    {l q : ℚ} {t m₂ : ℕ} {φ : RCFFormula}
    (h : canonicalEncodeThresholdLower d r boxes l q t = some (m₂, φ)) :
    m₂ = (Nat.unpair t).2 := by
  unfold canonicalEncodeThresholdLower encodeThresholdLowerCode at h
  dsimp only at h
  split_ifs at h
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  · simp at h

private theorem evalTerm_cScaledSubDiag_posDef_iff {s1 s2 : ℕ} {M : ℕ → ℕ → CxCode}
    (env : ℕ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ i j : Fin 2, evalCx env (M i.val j.val) = A i j)
    {c1 c2 : ℝ} (hc1 : 0 < c1) (hs1 : evalTerm env s1 = c1) (hs2 : evalTerm env s2 = c2) :
    holdsCode env (cPosDef2x2 (cScaledSubDiag s1 s2 M)) ↔
      (A - (((c2 / c1 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef := by
  rw [holdsCode_cPosDef2x2]
  have heq : Matrix.of (fun i j : Fin 2 => evalCx env (cScaledSubDiag s1 s2 M i.val j.val)) =
      (c1 : ℂ) • (A - (((c2 / c1 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j
    unfold cScaledSubDiag
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    have hMij := hM i j
    have hre : evalTerm env (M i.val j.val).1 = (A i j).re := congrArg Complex.re hMij
    have him : evalTerm env (M i.val j.val).2 = (A i j).im := congrArg Complex.im hMij
    by_cases hij : i = j
    · subst hij
      simp only [decide_true, ↓reduceIte, mul_one]
      apply Complex.ext
      · simp only [evalCx, evalTerm_cSub, evalTerm_cMul, hs1, hs2, hre, Complex.mul_re,
          Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [ne_of_gt hc1]
      · simp only [evalCx, evalTerm_cMul, hs1, him, Complex.mul_im, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [hij, hne, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero]
      apply Complex.ext
      · simp only [evalCx, evalTerm_cMul, hs1, hre, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      · simp only [evalCx, evalTerm_cMul, hs1, him, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
  rw [heq, posDef_smul_pos_iff hc1]

private theorem evalTerm_cDiagSubScaled_posDef_iff {s2 s1 : ℕ} {M : ℕ → ℕ → CxCode}
    (env : ℕ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ i j : Fin 2, evalCx env (M i.val j.val) = A i j)
    {c1 c2 : ℝ} (hc1 : 0 < c1) (hs1 : evalTerm env s1 = c1) (hs2 : evalTerm env s2 = c2) :
    holdsCode env (cPosDef2x2 (cDiagSubScaled s2 s1 M)) ↔
      ((((c2 / c1 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).PosDef := by
  rw [holdsCode_cPosDef2x2]
  have heq : Matrix.of (fun i j : Fin 2 => evalCx env (cDiagSubScaled s2 s1 M i.val j.val)) =
      (c1 : ℂ) • ((((c2 / c1 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A) := by
    ext i j
    unfold cDiagSubScaled
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    have hMij := hM i j
    have hre : evalTerm env (M i.val j.val).1 = (A i j).re := congrArg Complex.re hMij
    have him : evalTerm env (M i.val j.val).2 = (A i j).im := congrArg Complex.im hMij
    by_cases hij : i = j
    · subst hij
      simp only [decide_true, ↓reduceIte, mul_one]
      apply Complex.ext
      · simp only [evalCx, evalTerm_cSub, evalTerm_cMul, hs1, hs2, hre, Complex.mul_re,
          Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [ne_of_gt hc1]
      · simp only [evalCx, evalTerm_cNeg, evalTerm_cMul, hs1, him, Complex.mul_im, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_sub, add_zero, mul_neg]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [hij, hne, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_sub]
      apply Complex.ext
      · simp only [evalCx, evalTerm_cNeg, evalTerm_cMul, hs1, hre, Complex.mul_re, Complex.neg_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_neg]
      · simp only [evalCx, evalTerm_cNeg, evalTerm_cMul, hs1, him, Complex.mul_im, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_neg]
  rw [heq, posDef_smul_pos_iff hc1]

set_option maxHeartbeats 800000 in
private theorem flat_bound {base N : ℕ} (i j : Fin N) :
    base + (2 * (i.val * N + j.val) + 1) < base + 2 * (N * N) := by
  have hi : i.val + 1 ≤ N := i.isLt
  have hj : j.val < N := j.isLt
  have h : i.val * N + j.val < N * N := by
    calc i.val * N + j.val < i.val * N + N := Nat.add_lt_add_left hj _
      _ = (i.val + 1) * N := (Nat.succ_mul i.val N).symm
      _ ≤ N * N := Nat.mul_le_mul_right N hi
  omega

private theorem flat_bound_le {base N M : ℕ} (hM : base + 2 * (N * N) ≤ M) (i j : Fin N) :
    base + (2 * (i.val * N + j.val) + 1) < M :=
  lt_of_lt_of_le (flat_bound i j) hM

set_option maxHeartbeats 1200000 in
/-- **Exact Tarski semantics of `canonicalEncodeThresholdLower`:**
accepts at stage `t` (with `(k, m) = Nat.unpair t`) iff `2 ≤ d ∧ 1 ≤ r ∧ r < m ∧ k ≤ m ∧ 0 < l < q`
and there exists a single two-window local witness `X : TwoCopyObs d (2k + 1)` that passes BOTH
the `AdmissibleEta` scalar tests AND the `(α, C_ν)` `2×2` `PosDef` tests for EVERY Hermitian
`pHat ∈ boxes` with explicit rational thresholds `(tlParamA l q, tlParamC l q, tlParamE l q)`. -/
theorem canonicalEncodeThresholdLower_holds_iff (d r : ℕ) (boxes : FiniteBoxTable d r)
    (l q : ℚ) (t : ℕ) :
    (∃ m₂ φ, canonicalEncodeThresholdLower d r boxes l q t = some (m₂, φ) ∧
      φ.Holds (fun _ => 0)) ↔
    ∃ (hd : 2 ≤ d) (hr : 1 ≤ r) (hrm : r < (Nat.unpair t).2) (hkm : (Nat.unpair t).1 ≤ (Nat.unpair t).2)
      (_hl : 0 < l) (_hlq : l < q),
      let k := (Nat.unpair t).1
      let m := (Nat.unpair t).2
      ∃ X : TwoCopyObs d (2 * k + 1),
        ∀ pHat : LocalObs d r,
          (∀ σ τ, (boxes σ τ).Mem (pHat σ τ)) →
          pHat.IsHermitian →
          let Xe := embedTwoWindow hkm X
          let Z := twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X
          let a : ℝ := (tlParamA l q : ℝ)
          let c : ℝ := (tlParamC l q : ℝ)
          let e : ℝ := (tlParamE l q : ℝ)
          (∀ η : TwoCopyObs d (m + (2 * m + 1) + m),
            AdmissibleEta d r m hr (le_of_lt hrm) pHat η →
            a ^ 2 < (twoCopyEval η (Xeᴴ * Xe)).re ∧
            (twoCopyEval η (Xeᴴ * Xe)).re < c ^ 2 ∧
            (twoCopyEval η (Zᴴ * Z)).re < e ^ 2) ∧
          (∀ (α : LocalObs d (m + (2 * m + 1) + m))
             (C_ν : ChoiMatrix (Fin (m + (2 * m + 1) + m) → Fin d) (Fin 2)),
            IsDensityMatrix α →
            SatisfiesEq14 d r m hr (le_of_lt hrm) pHat α 0 →
            AdmissibleNu d r m hr (le_of_lt hrm) pHat (l : ℝ) C_ν →
            (stateTensorChoi α C_ν (Xeᴴ * Xe) - ((a ^ 2 : ℝ) : ℂ) • 1).PosDef ∧
            (((c ^ 2 : ℝ) : ℂ) • 1 - stateTensorChoi α C_ν (Xeᴴ * Xe)).PosDef ∧
            (((e ^ 2 : ℝ) : ℂ) • 1 - stateTensorChoi α C_ν (Zᴴ * Z)).PosDef) := by
  let k := (Nat.unpair t).1
  let m := (Nat.unpair t).2
  unfold canonicalEncodeThresholdLower encodeThresholdLowerCode
  dsimp only
  rw [isPosRatCodeBool_codeRat, isPosRatCodeBool_codeRat]
  by_cases hguard : 2 ≤ d ∧ 1 ≤ r ∧ r < m ∧ k ≤ m ∧ 0 < l ∧ l < q
  · rcases hguard with ⟨hd, hr, hrm, hkm, hl, hlq⟩
    have hq : 0 < q := lt_trans hl hlq
    have hd0 : 0 < d := by omega
    have hlt_bool : isPosLtRatCodeBool (codeRat l) (codeRat q) = true := by
      rw [isPosLtRatCodeBool_codeRat hl hq]; exact decide_eq_true hlq
    have hcond : (decide (2 ≤ d) && decide (1 ≤ r) && decide (r < m) && decide (k ≤ m) &&
        decide (0 < l) && decide (0 < q) && isPosLtRatCodeBool (codeRat l) (codeRat q)) = true := by
      simp [hd, hr, hrm, hkm, hl, hq, hlt_bool]
    rw [if_pos hcond]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    have hiff_ex : (∃ m₂ φ, (m = m₂ ∧ decodeRCFFormula
        (encodeThresholdLowerBody d r (codeBoxTable d r boxes) (codeRat l) (codeRat q) k m) = φ) ∧
        φ.Holds (fun _ => 0)) ↔
        holdsCode (fun _ => 0) (encodeThresholdLowerBody d r (codeBoxTable d r boxes) (codeRat l) (codeRat q) k m) := by
      constructor
      · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; exact h
      · intro h; exact ⟨m, _, ⟨rfl, rfl⟩, h⟩
    rw [hiff_ex]
    -- Prove equivalence with the inner mathematical statement once the guard is unpacked!
    suffices hcore :
        holdsCode (fun _ => 0) (encodeThresholdLowerBody d r (codeBoxTable d r boxes) (codeRat l) (codeRat q) k m) ↔
        ∃ X : TwoCopyObs d (2 * k + 1),
          ∀ pHat : LocalObs d r,
            (∀ σ τ, (boxes σ τ).Mem (pHat σ τ)) →
            pHat.IsHermitian →
            let Xe := embedTwoWindow hkm X
            let Z := twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X
            let a : ℝ := (tlParamA l q : ℝ)
            let c : ℝ := (tlParamC l q : ℝ)
            let e : ℝ := (tlParamE l q : ℝ)
            (∀ η : TwoCopyObs d (m + (2 * m + 1) + m),
              AdmissibleEta d r m hr (le_of_lt hrm) pHat η →
              a ^ 2 < (twoCopyEval η (Xeᴴ * Xe)).re ∧
              (twoCopyEval η (Xeᴴ * Xe)).re < c ^ 2 ∧
              (twoCopyEval η (Zᴴ * Z)).re < e ^ 2) ∧
            (∀ (α : LocalObs d (m + (2 * m + 1) + m))
               (C_ν : ChoiMatrix (Fin (m + (2 * m + 1) + m) → Fin d) (Fin 2)),
              IsDensityMatrix α →
              SatisfiesEq14 d r m hr (le_of_lt hrm) pHat α 0 →
              AdmissibleNu d r m hr (le_of_lt hrm) pHat (l : ℝ) C_ν →
              (stateTensorChoi α C_ν (Xeᴴ * Xe) - ((a ^ 2 : ℝ) : ℂ) • 1).PosDef ∧
              (((c ^ 2 : ℝ) : ℂ) • 1 - stateTensorChoi α C_ν (Xeᴴ * Xe)).PosDef ∧
              (((e ^ 2 : ℝ) : ℂ) • 1 - stateTensorChoi α C_ν (Zᴴ * Z)).PosDef) by
      exact hcore.trans ⟨fun h => ⟨hd, hr, hrm, hkm, hl, hlq, h⟩, fun ⟨_, _, _, _, _, _, h⟩ => h⟩
    let Nr := d ^ r
    let lenI := m + (2 * m + 1) + m
    let NI := d ^ lenI
    let NJ := d ^ (2 * m + 1)
    let NK := d ^ (2 * k + 1)
    let N2I := NI * NI
    let N2K := NK * NK
    let dep1 := 2 * (N2K * N2K)
    let dep2 := dep1 + 2 * (Nr * Nr)
    let depEta := dep2 + 2 * (N2I * N2I)
    let depA := dep2 + 2 * (NI * NI)
    let depNu := depA + 2 * ((2 * NI) * (2 * NI))
    let depT := depNu + 2 * ((NJ * NJ) * (NJ * NJ))
    have hNr_pos : 0 < Nr := Nat.pow_pos hd0
    have hNI_pos : 0 < NI := Nat.pow_pos hd0
    have hNJ_pos : 0 < NJ := Nat.pow_pos hd0
    have hNK_pos : 0 < NK := Nat.pow_pos hd0
    have hN2I_pos : 0 < N2I := Nat.mul_pos hNI_pos hNI_pos
    have hN2K_pos : 0 < N2K := Nat.mul_pos hNK_pos hNK_pos
    have h2NI_pos : 0 < 2 * NI := Nat.mul_pos (by norm_num) hNI_pos
    have hNJ2_pos : 0 < NJ * NJ := Nat.mul_pos hNJ_pos hNJ_pos
    have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h4q2_pos : (0 : ℝ) < (4 * (q : ℝ)) * (4 * (q : ℝ)) := by positivity
    have h4l2_pos : (0 : ℝ) < (4 * (l : ℝ)) * (4 * (l : ℝ)) := by positivity
    have h64_pos : (0 : ℝ) < (64 : ℝ) := by norm_num
    have ha_sq : ((3 * (q : ℝ) + (l : ℝ)) * (3 * (q : ℝ) + (l : ℝ))) / ((4 * (q : ℝ)) * (4 * (q : ℝ))) =
        ((tlParamA l q : ℝ) ^ 2) := by
      unfold tlParamA; push_cast; field_simp [ne_of_gt hqR]
    have hc_sq : (((q : ℝ) + 3 * (l : ℝ)) * ((q : ℝ) + 3 * (l : ℝ))) / ((4 * (l : ℝ)) * (4 * (l : ℝ))) =
        ((tlParamC l q : ℝ) ^ 2) := by
      unfold tlParamC; push_cast; field_simp [ne_of_gt hlR]
    have he_sq : (((q : ℝ) - (l : ℝ)) * ((q : ℝ) - (l : ℝ))) / (64 : ℝ) =
        ((tlParamE l q : ℝ) ^ 2) := by
      unfold tlParamE; push_cast; ring
    -- Common evaluation bridge for fixed `env2` encoding `(X, pHat)`:
    have hbody_iff : ∀ (env2 : ℕ → ℝ) (X : TwoCopyObs d (2 * k + 1)) (pHat : LocalObs d r),
        (∀ i j : Fin N2K, evalCx env2 (cxVarAt dep2 0 (i.val * N2K + j.val)) =
          X ((twoCopyConfigEquiv d (2 * k + 1) hd0).symm i) ((twoCopyConfigEquiv d (2 * k + 1) hd0).symm j)) →
        (∀ i j : Fin Nr, evalCx env2 (cxVarAt dep2 dep1 (i.val * Nr + j.val)) =
          pHat (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)) →
        (holdsCode env2 (cAnd (cInBoxTable Nr dep2 dep1 (codeBoxTable d r boxes))
            (cIsHermitian Nr (fun a b => cxVarAt dep2 dep1 (a * Nr + b)))) ↔
          ((∀ σ τ, (boxes σ τ).Mem (pHat σ τ)) ∧ pHat.IsHermitian)) ∧
        (holdsCode env2
          (let tL := cConst (codeRat l); let tQ := cConst (codeRat q)
           let t4Q := cMul (cConst (codeNatRat 4)) tQ
           let t3QpL := cAdd (cMul (cConst (codeNatRat 3)) tQ) tL
           let t4L := cMul (cConst (codeNatRat 4)) tL
           let tQp3L := cAdd tQ (cMul (cConst (codeNatRat 3)) tL)
           let tQmL := cSub tQ tL
           let s4Q2 := cMul t4Q t4Q; let s3QpL2 := cMul t3QpL t3QpL
           let s4L2 := cMul t4L t4L; let sQp3L2 := cMul tQp3L tQp3L
           let s64 := cConst (codeNatRat 64); let sQmL2 := cMul tQmL tQmL
           let xAt (dep a b : ℕ) : CxCode := cxVarAt dep 0 (a * N2K + b)
           let pAt (dep a b : ℕ) : CxCode := cxVarAt dep dep1 (a * Nr + b)
           let etaAt (dep a b : ℕ) : CxCode := cxVarAt dep dep2 (a * N2I + b)
           let trEta : CxCode := cxSumList ((List.range N2I).map (fun i => etaAt depEta i i))
           let admEta : ℕ :=
             cAnd (cPosSemidef N2I depEta etaAt)
               (cAnd (cAnd (cEq trEta.1 cOne) (cEq trEta.2 cZero))
                 (cAnd (cSatisfiesEq14Zero d r m depEta pAt (fun dep => cTwoCopyLeftMarg NI (etaAt dep)))
                       (cSatisfiesEq14Zero d r m depEta pAt (fun dep => cTwoCopyRightMarg NI (etaAt dep)))))
           let xeEta := cEmbedTwoWindow d k m (xAt depEta)
           let xeHEta (a b : ℕ) : CxCode := cxConj (xeEta b a)
           let zEta := cTwoWindowZ d r k m (pAt depEta) (xAt depEta)
           let zHEta (a b : ℕ) : CxCode := cxConj (zEta b a)
           let etaXX := cDensityEval N2I (etaAt depEta) (cMatMulEntry N2I xeHEta xeEta)
           let etaZZ := cDensityEval N2I (etaAt depEta) (cMatMulEntry N2I zHEta zEta)
           let etaConcl : ℕ :=
             cAnd (cLt s3QpL2 (cMul s4Q2 etaXX.1))
               (cAnd (cLt (cMul s4L2 etaXX.1) sQp3L2)
                     (cLt (cMul s64 etaZZ.1) sQmL2))
           cForallN (2 * (N2I * N2I)) (cImp admEta etaConcl)) ↔
          ∀ η : TwoCopyObs d lenI,
            AdmissibleEta d r m hr (le_of_lt hrm) pHat η →
            (tlParamA l q : ℝ) ^ 2 < (twoCopyEval η ((embedTwoWindow hkm X)ᴴ * embedTwoWindow hkm X)).re ∧
            (twoCopyEval η ((embedTwoWindow hkm X)ᴴ * embedTwoWindow hkm X)).re < (tlParamC l q : ℝ) ^ 2 ∧
            (twoCopyEval η ((twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X)ᴴ *
              twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X)).re < (tlParamE l q : ℝ) ^ 2) ∧
        (holdsCode env2
          (let tL := cConst (codeRat l); let tQ := cConst (codeRat q)
           let t4Q := cMul (cConst (codeNatRat 4)) tQ
           let t3QpL := cAdd (cMul (cConst (codeNatRat 3)) tQ) tL
           let t4L := cMul (cConst (codeNatRat 4)) tL
           let tQp3L := cAdd tQ (cMul (cConst (codeNatRat 3)) tL)
           let tQmL := cSub tQ tL
           let s4Q2 := cMul t4Q t4Q; let s3QpL2 := cMul t3QpL t3QpL
           let s4L2 := cMul t4L t4L; let sQp3L2 := cMul tQp3L tQp3L
           let s64 := cConst (codeNatRat 64); let sQmL2 := cMul tQmL tQmL
           let xAt (dep a b : ℕ) : CxCode := cxVarAt dep 0 (a * N2K + b)
           let pAt (dep a b : ℕ) : CxCode := cxVarAt dep dep1 (a * Nr + b)
           let aAt (dep a b : ℕ) : CxCode := cxVarAt dep dep2 (a * NI + b)
           let nuAt (dep a b : ℕ) : CxCode := cxVarAt dep depA (a * (2 * NI) + b)
           let trA : CxCode := cxSumList ((List.range NI).map (fun i => aAt depNu i i))
           let densA : ℕ := cAnd (cPosSemidef NI depNu aAt) (cAnd (cEq trA.1 cOne) (cEq trA.2 cZero))
           let eq14A : ℕ := cSatisfiesEq14Zero d r m depNu pAt aAt
           let tAt (dep a b : ℕ) : CxCode := cxVarAt dep depNu (a * (NJ * NJ) + b)
           let hjT := cMeetingHamOnI d r m (pAt depT)
           let extH (a b : ℕ) : CxCode := cxSub (cExtendChannelId d m (tAt depT) hjT a b) (hjT a b)
           let tM := cConst (codeNatRat m)
           let nuDiff0 := cApplyUCPChoi NI (nuAt depT) extH 0 0
           let nuDiff1 := cApplyUCPChoi NI (nuAt depT) extH 1 1
           let nuLowering : ℕ :=
             cForallN (2 * ((NJ * NJ) * (NJ * NJ)))
               (cImp (cIsUCPChoi NJ NJ depT tAt)
                 (cAnd (cLe (cNeg tL) (cMul tM nuDiff0.1))
                       (cLe (cNeg tL) (cMul tM nuDiff1.1))))
           let admNu : ℕ := cAnd (cIsUCPChoi NI 2 depNu nuAt) nuLowering
           let xeNu := cEmbedTwoWindow d k m (xAt depNu)
           let xeHNu (a b : ℕ) : CxCode := cxConj (xeNu b a)
           let zNu := cTwoWindowZ d r k m (pAt depNu) (xAt depNu)
           let zHNu (a b : ℕ) : CxCode := cxConj (zNu b a)
           let mXX := cStateTensorChoi NI (aAt depNu) (nuAt depNu) (cMatMulEntry N2I xeHNu xeNu)
           let mZZ := cStateTensorChoi NI (aAt depNu) (nuAt depNu) (cMatMulEntry N2I zHNu zNu)
           let nuConcl : ℕ :=
             cAnd (cPosDef2x2 (cScaledSubDiag s4Q2 s3QpL2 mXX))
               (cAnd (cPosDef2x2 (cDiagSubScaled sQp3L2 s4L2 mXX))
                     (cPosDef2x2 (cDiagSubScaled sQmL2 s64 mZZ)))
           cForallN (2 * (NI * NI))
             (cForallN (2 * ((2 * NI) * (2 * NI)))
               (cImp (cAnd densA (cAnd eq14A admNu)) nuConcl))) ↔
          ∀ (α : LocalObs d lenI) (C_ν : ChoiMatrix (Fin lenI → Fin d) (Fin 2)),
            IsDensityMatrix α →
            SatisfiesEq14 d r m hr (le_of_lt hrm) pHat α 0 →
            AdmissibleNu d r m hr (le_of_lt hrm) pHat (l : ℝ) C_ν →
            (stateTensorChoi α C_ν ((embedTwoWindow hkm X)ᴴ * embedTwoWindow hkm X) -
              (((tlParamA l q : ℝ) ^ 2 : ℝ) : ℂ) • 1).PosDef ∧
            ((((tlParamC l q : ℝ) ^ 2 : ℝ) : ℂ) • 1 -
              stateTensorChoi α C_ν ((embedTwoWindow hkm X)ᴴ * embedTwoWindow hkm X)).PosDef ∧
            ((((tlParamE l q : ℝ) ^ 2 : ℝ) : ℂ) • 1 -
              stateTensorChoi α C_ν ((twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X)ᴴ *
                twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X)).PosDef) := by
      intro env2 X pHat hX2 hP2
      refine ⟨?_, ?_, ?_⟩
      · -- 1. Box + Hermiticity guard
        rw [holdsCode_cAnd, holdsCode_cIsHermitian]
        refine and_congr ?_ ?_
        · unfold cInBoxTable; rw [holdsCode_cAndList]
          simp only [List.mem_flatMap, List.mem_map, List.mem_range]
          constructor
          · intro hall σ τ
            let i := finFunctionFinEquiv σ; let j := finFunctionFinEquiv τ
            have hf := hall _ ⟨i.val, i.isLt, j.val, j.isLt, rfl⟩
            have hget := codeBoxTable_getD d r boxes i j (codeBox (RatComplexBox.ofInt 0))
            rw [hget] at hf
            simp only [codeBox, Nat.unpair_pair, holdsCode_cAnd, holdsCode_cLe, evalTerm_cConst,
              decodeRatCode_codeRat, i, j, Equiv.symm_apply_apply] at hf
            have hpij := hP2 i j
            have hre := congrArg Complex.re hpij; have him := congrArg Complex.im hpij
            simp only [evalCx, i, j, Equiv.symm_apply_apply] at hre him
            rw [hre, him] at hf
            exact ⟨hf.1.1, hf.1.2, hf.2.1, hf.2.2⟩
          · intro hmem f ⟨i, hi, j, hj, hf⟩; subst hf
            have hget := codeBoxTable_getD d r boxes ⟨i, hi⟩ ⟨j, hj⟩ (codeBox (RatComplexBox.ofInt 0))
            rw [hget]
            simp only [codeBox, Nat.unpair_pair, holdsCode_cAnd, holdsCode_cLe, evalTerm_cConst,
              decodeRatCode_codeRat]
            have hpij := hP2 ⟨i, hi⟩ ⟨j, hj⟩
            have hre := congrArg Complex.re hpij; have him := congrArg Complex.im hpij
            simp only [evalCx] at hre him
            rw [hre, him]
            have hm := hmem (finFunctionFinEquiv.symm ⟨i, hi⟩) (finFunctionFinEquiv.symm ⟨j, hj⟩)
            exact ⟨⟨hm.1, hm.2.1⟩, ⟨hm.2.2.1, hm.2.2.2⟩⟩
        · constructor
          · intro hH; ext σ τ
            have h1 := congrFun (congrFun hH.eq (finFunctionFinEquiv σ)) (finFunctionFinEquiv τ)
            simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hP2, Equiv.symm_apply_apply] at h1
            exact h1
          · intro hH; ext i j
            simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hP2]
            exact congrFun (congrFun hH.eq (finFunctionFinEquiv.symm i)) (finFunctionFinEquiv.symm j)
      · -- 2. `etaBranch`
        let e2 := twoCopyConfigEquiv d lenI hd0
        dsimp only
        rw [holdsCode_cForallN]
        have heta_body : ∀ (v : Fin (2 * (N2I * N2I)) → ℝ) (η : TwoCopyObs d lenI),
            (∀ i j : Fin N2I, evalCx (prependVec v env2) (cxVarAt depEta dep2 (i.val * N2I + j.val)) =
              η (e2.symm i) (e2.symm j)) →
            (holdsCode (prependVec v env2)
              (let tL := cConst (codeRat l); let tQ := cConst (codeRat q)
               let t4Q := cMul (cConst (codeNatRat 4)) tQ
               let t3QpL := cAdd (cMul (cConst (codeNatRat 3)) tQ) tL
               let t4L := cMul (cConst (codeNatRat 4)) tL
               let tQp3L := cAdd tQ (cMul (cConst (codeNatRat 3)) tL)
               let tQmL := cSub tQ tL
               let s4Q2 := cMul t4Q t4Q; let s3QpL2 := cMul t3QpL t3QpL
               let s4L2 := cMul t4L t4L; let sQp3L2 := cMul tQp3L tQp3L
               let s64 := cConst (codeNatRat 64); let sQmL2 := cMul tQmL tQmL
               let xAt (dep a b : ℕ) : CxCode := cxVarAt dep 0 (a * N2K + b)
               let pAt (dep a b : ℕ) : CxCode := cxVarAt dep dep1 (a * Nr + b)
               let etaAt (dep a b : ℕ) : CxCode := cxVarAt dep dep2 (a * N2I + b)
               let trEta : CxCode := cxSumList ((List.range N2I).map (fun i => etaAt depEta i i))
               let admEta : ℕ :=
                 cAnd (cPosSemidef N2I depEta etaAt)
                   (cAnd (cAnd (cEq trEta.1 cOne) (cEq trEta.2 cZero))
                     (cAnd (cSatisfiesEq14Zero d r m depEta pAt (fun dep => cTwoCopyLeftMarg NI (etaAt dep)))
                           (cSatisfiesEq14Zero d r m depEta pAt (fun dep => cTwoCopyRightMarg NI (etaAt dep)))))
               let xeEta := cEmbedTwoWindow d k m (xAt depEta)
               let xeHEta (a b : ℕ) : CxCode := cxConj (xeEta b a)
               let zEta := cTwoWindowZ d r k m (pAt depEta) (xAt depEta)
               let zHEta (a b : ℕ) : CxCode := cxConj (zEta b a)
               let etaXX := cDensityEval N2I (etaAt depEta) (cMatMulEntry N2I xeHEta xeEta)
               let etaZZ := cDensityEval N2I (etaAt depEta) (cMatMulEntry N2I zHEta zEta)
               cImp admEta
                 (cAnd (cLt s3QpL2 (cMul s4Q2 etaXX.1))
                   (cAnd (cLt (cMul s4L2 etaXX.1) sQp3L2)
                         (cLt (cMul s64 etaZZ.1) sQmL2)))) ↔
            (AdmissibleEta d r m hr (le_of_lt hrm) pHat η →
              (tlParamA l q : ℝ) ^ 2 < (twoCopyEval η ((embedTwoWindow hkm X)ᴴ * embedTwoWindow hkm X)).re ∧
              (twoCopyEval η ((embedTwoWindow hkm X)ᴴ * embedTwoWindow hkm X)).re < (tlParamC l q : ℝ) ^ 2 ∧
              (twoCopyEval η ((twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X)ᴴ *
                twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X)).re < (tlParamE l q : ℝ) ^ 2)) := by
          intro v η hη
          let envE := prependVec v env2
          have hXE : ∀ i j : Fin N2K, evalCx envE (cxVarAt depEta 0 (i.val * N2K + j.val)) =
              X ((twoCopyConfigEquiv d (2 * k + 1) hd0).symm i) ((twoCopyConfigEquiv d (2 * k + 1) hd0).symm j) := fun i j => by
            rw [evalCx_cxVarAt_outer (base := dep2) (flat_bound_le (by dsimp only [dep2, dep1]; omega) i j) v env2]
            exact hX2 i j
          have hPE : ∀ i j : Fin Nr, evalCx envE (cxVarAt depEta dep1 (i.val * Nr + j.val)) =
              pHat (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
            rw [evalCx_cxVarAt_outer (base := dep2) (flat_bound_le (by dsimp only [dep2]; omega) i j) v env2]
            exact hP2 i j
          rw [holdsCode_cImp]
          refine imp_congr ?_ ?_
          · -- `admEta ↔ AdmissibleEta`
            unfold AdmissibleEta IsTwoCopyDensityMatrix
            have hpsd : holdsCode envE (cPosSemidef N2I depEta (fun dep a b => cxVarAt dep dep2 (a * N2I + b))) ↔
                η.PosSemidef := by
              rw [holdsCode_cPosSemidef N2I depEta _ envE (fun w i j =>
                evalCx_cxVarAt_outer (base := depEta) (flat_bound_le (by dsimp only [depEta]; omega) i j) w envE)]
              have hM : Matrix.of (fun i j : Fin N2I => evalCx envE (cxVarAt depEta dep2 (i.val * N2I + j.val))) =
                  Matrix.submatrix η e2.symm e2.symm := by ext i j; exact hη i j
              rw [hM]
              exact ⟨fun h => (show Matrix.submatrix (Matrix.submatrix η e2.symm e2.symm) e2 e2 = η by ext a b; simp) ▸ h.submatrix e2,
                     fun h => h.submatrix e2.symm⟩
            have htr : holdsCode envE (cAnd
                (cEq (cxSumList ((List.range N2I).map (fun i => cxVarAt depEta dep2 (i * N2I + i)))).1 cOne)
                (cEq (cxSumList ((List.range N2I).map (fun i => cxVarAt depEta dep2 (i * N2I + i)))).2 cZero)) ↔
                Matrix.trace η = 1 := by
              simp only [holdsCode_cAnd, holdsCode_cEq, evalTerm_cOne, evalTerm_cZero]
              have htrE : evalCx envE (cxSumList ((List.range N2I).map (fun i => cxVarAt depEta dep2 (i * N2I + i)))) =
                  Matrix.trace η := by
                unfold Matrix.trace Matrix.diag
                rw [evalCx_cxSumList, List.map_map, list_map_range_sum, ← Equiv.sum_comp e2.symm]
                exact Finset.sum_congr rfl (fun i _ => hη i i)
              rw [← htrE]
              exact ⟨fun ⟨h1, h2⟩ => Complex.ext h1 h2, fun h => ⟨congrArg Complex.re h, congrArg Complex.im h⟩⟩
            have hL14 := holdsCode_cSatisfiesEq14Zero (d := d) (r := r) (m := m) (dep := depEta)
              hd0 hr (le_of_lt hrm) envE
              (fun dep a b => cxVarAt dep dep1 (a * Nr + b))
              (fun dep => cTwoCopyLeftMarg NI (fun a b => cxVarAt dep dep2 (a * N2I + b)))
              pHat (twoCopyLeftMarginal η)
              (fun w i j => by rw [evalCx_cxVarAt_outer (base := depEta) (flat_bound_le (by dsimp only [depEta, dep2, Nr]; omega) i j) w envE]; exact hPE i j)
              (fun w a b => evalCx_cTwoCopyLeftMarg hd0 (prependVec w envE) _ η (fun i j => by
                rw [evalCx_cxVarAt_outer (base := depEta) (flat_bound_le (by dsimp only [depEta, N2I, NI, lenI]; omega) i j) w envE]; exact hη i j) a b)
            have hR14 := holdsCode_cSatisfiesEq14Zero (d := d) (r := r) (m := m) (dep := depEta)
              hd0 hr (le_of_lt hrm) envE
              (fun dep a b => cxVarAt dep dep1 (a * Nr + b))
              (fun dep => cTwoCopyRightMarg NI (fun a b => cxVarAt dep dep2 (a * N2I + b)))
              pHat (twoCopyRightMarginal η)
              (fun w i j => by rw [evalCx_cxVarAt_outer (base := depEta) (flat_bound_le (by dsimp only [depEta, dep2, Nr]; omega) i j) w envE]; exact hPE i j)
              (fun w a b => evalCx_cTwoCopyRightMarg hd0 (prependVec w envE) _ η (fun i j => by
                rw [evalCx_cxVarAt_outer (base := depEta) (flat_bound_le (by dsimp only [depEta, N2I, NI, lenI]; omega) i j) w envE]; exact hη i j) a b)
            have hstep1 : holdsCode envE
                (cAnd (cPosSemidef N2I depEta (fun dep a b => cxVarAt dep dep2 (a * N2I + b)))
                  (cAnd (cAnd (cEq (cxSumList ((List.range N2I).map (fun i => cxVarAt depEta dep2 (i * N2I + i)))).1 cOne)
                              (cEq (cxSumList ((List.range N2I).map (fun i => cxVarAt depEta dep2 (i * N2I + i)))).2 cZero))
                    (cAnd (cSatisfiesEq14Zero d r m depEta (fun dep a b => cxVarAt dep dep1 (a * Nr + b)) (fun dep => cTwoCopyLeftMarg NI (fun a b => cxVarAt dep dep2 (a * N2I + b))))
                          (cSatisfiesEq14Zero d r m depEta (fun dep a b => cxVarAt dep dep1 (a * Nr + b)) (fun dep => cTwoCopyRightMarg NI (fun a b => cxVarAt dep dep2 (a * N2I + b))))))) ↔
                (η.PosSemidef ∧ (Matrix.trace η = 1 ∧ (SatisfiesEq14 d r m hr (le_of_lt hrm) pHat (twoCopyLeftMarginal η) 0 ∧
                  SatisfiesEq14 d r m hr (le_of_lt hrm) pHat (twoCopyRightMarginal η) 0))) := by
              rw [holdsCode_cAnd]
              refine and_congr hpsd ?_
              rw [holdsCode_cAnd]
              refine and_congr htr ?_
              rw [holdsCode_cAnd]
              exact and_congr hL14 hR14
            exact hstep1.trans ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
          · -- `etaConcl ↔ scalar bounds`
            have hxe := evalCx_cEmbedTwoWindow hd0 hkm envE (fun a b => cxVarAt depEta 0 (a * N2K + b)) X hXE
            have hxeH : ∀ i j : Fin N2I, evalCx envE (cxConj (cEmbedTwoWindow d k m (fun a b => cxVarAt depEta 0 (a * N2K + b)) j.val i.val)) =
                (embedTwoWindow hkm X)ᴴ (e2.symm i) (e2.symm j) := fun i j => by
              rw [evalCx_cxConj, hxe j i]; rfl
            have hz := evalCx_cTwoWindowZ hd0 hr (le_of_lt hrm) hkm envE
              (fun a b => cxVarAt depEta dep1 (a * Nr + b)) (fun a b => cxVarAt depEta 0 (a * N2K + b)) pHat X hPE hXE
            have hzH : ∀ i j : Fin N2I, evalCx envE (cxConj (cTwoWindowZ d r k m (fun a b => cxVarAt depEta dep1 (a * Nr + b))
                (fun a b => cxVarAt depEta 0 (a * N2K + b)) j.val i.val)) =
                (twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X)ᴴ (e2.symm i) (e2.symm j) := fun i j => by
              rw [evalCx_cxConj, hz j i]; rfl
            have hXX_eq : evalCx envE (cDensityEval N2I (fun a b => cxVarAt depEta dep2 (a * N2I + b))
                (cMatMulEntry N2I (fun a b => cxConj (cEmbedTwoWindow d k m (fun i j => cxVarAt depEta 0 (i * N2K + j)) b a))
                  (cEmbedTwoWindow d k m (fun i j => cxVarAt depEta 0 (i * N2K + j))))) =
                twoCopyEval η ((embedTwoWindow hkm X)ᴴ * embedTwoWindow hkm X) :=
              evalCx_cDensityEval_general e2 envE _ _ η _ hη
                (evalCx_cMatMulEntry_general e2 envE _ _ _ _ hxeH hxe)
            have hZZ_eq : evalCx envE (cDensityEval N2I (fun a b => cxVarAt depEta dep2 (a * N2I + b))
                (cMatMulEntry N2I (fun a b => cxConj (cTwoWindowZ d r k m (fun i j => cxVarAt depEta dep1 (i * Nr + j))
                    (fun i j => cxVarAt depEta 0 (i * N2K + j)) b a))
                  (cTwoWindowZ d r k m (fun i j => cxVarAt depEta dep1 (i * Nr + j))
                    (fun i j => cxVarAt depEta 0 (i * N2K + j))))) =
                twoCopyEval η ((twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X)ᴴ *
                  twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X) :=
              evalCx_cDensityEval_general e2 envE _ _ η _ hη
                (evalCx_cMatMulEntry_general e2 envE _ _ _ _ hzH hz)
            have hXX_re := congrArg Complex.re hXX_eq
            have hZZ_re := congrArg Complex.re hZZ_eq
            simp only [holdsCode_cAnd, holdsCode_cLt, evalTerm_cMul, evalTerm_cAdd, evalTerm_cSub,
              evalTerm_cConst, decodeRatCode_codeRat, codeNatRat_eq, Rat.cast_ofNat]
            change ((3 * (q : ℝ) + (l : ℝ)) * (3 * (q : ℝ) + (l : ℝ)) <
              (4 * (q : ℝ)) * (4 * (q : ℝ)) * evalTerm envE _ ∧
              (4 * (l : ℝ)) * (4 * (l : ℝ)) * evalTerm envE _ <
              ((q : ℝ) + 3 * (l : ℝ)) * ((q : ℝ) + 3 * (l : ℝ)) ∧
              64 * evalTerm envE _ < ((q : ℝ) - (l : ℝ)) * ((q : ℝ) - (l : ℝ))) ↔ _
            rw [show evalTerm envE _ = (twoCopyEval η ((embedTwoWindow hkm X)ᴴ * embedTwoWindow hkm X)).re from hXX_re,
                show evalTerm envE _ = (twoCopyEval η ((twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X)ᴴ *
                  twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X)).re from hZZ_re]
            rw [← ha_sq, ← hc_sq, ← he_sq, div_lt_iff₀ h4q2_pos, lt_div_iff₀ h4l2_pos, lt_div_iff₀ h64_pos]
            constructor <;> (rintro ⟨h1, h2, h3⟩; refine ⟨by linarith, by linarith, by linarith⟩)
        constructor
        · intro hall η
          let Mη : Matrix (Fin N2I) (Fin N2I) ℂ := fun i j => η (e2.symm i) (e2.symm j)
          exact (heta_body (packMatVec hN2I_pos Mη) η (fun i j =>
            evalCx_packMatVec (base := dep2) hN2I_pos Mη env2 i j)).mp (hall (packMatVec hN2I_pos Mη))
        · intro hall v
          let η : TwoCopyObs d lenI := fun σ τ => unpackMatVec v (e2 σ) (e2 τ)
          exact (heta_body v η (fun i j => by rw [evalCx_unpackMatVec (base := dep2) v env2 i j]; simp [η])).mpr (hall η)
      · -- 3. `nuBranch`
        let e2 := twoCopyConfigEquiv d lenI hd0
        let eNu := (Equiv.prodCongr (Equiv.refl (Fin 2)) finFunctionFinEquiv).trans (rowMajorEquiv 2 NI hNI_pos)
        let eT := twoCopyConfigEquiv d (2 * m + 1) hd0
        dsimp only
        rw [holdsCode_cForallN]
        have hnu_body : ∀ (va : Fin (2 * (NI * NI)) → ℝ) (vnu : Fin (2 * ((2 * NI) * (2 * NI))) → ℝ)
            (α : LocalObs d lenI) (C_ν : ChoiMatrix (Fin lenI → Fin d) (Fin 2)),
            (∀ i j : Fin NI, evalCx (prependVec vnu (prependVec va env2)) (cxVarAt depNu dep2 (i.val * NI + j.val)) =
              α (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)) →
            (∀ p q : Fin (2 * NI), evalCx (prependVec vnu (prependVec va env2)) (cxVarAt depNu depA (p.val * (2 * NI) + q.val)) =
              C_ν (eNu.symm p) (eNu.symm q)) →
            (holdsCode (prependVec vnu (prependVec va env2))
              (let tL := cConst (codeRat l); let tQ := cConst (codeRat q)
               let t4Q := cMul (cConst (codeNatRat 4)) tQ
               let t3QpL := cAdd (cMul (cConst (codeNatRat 3)) tQ) tL
               let t4L := cMul (cConst (codeNatRat 4)) tL
               let tQp3L := cAdd tQ (cMul (cConst (codeNatRat 3)) tL)
               let tQmL := cSub tQ tL
               let s4Q2 := cMul t4Q t4Q; let s3QpL2 := cMul t3QpL t3QpL
               let s4L2 := cMul t4L t4L; let sQp3L2 := cMul tQp3L tQp3L
               let s64 := cConst (codeNatRat 64); let sQmL2 := cMul tQmL tQmL
               let xAt (dep a b : ℕ) : CxCode := cxVarAt dep 0 (a * N2K + b)
               let pAt (dep a b : ℕ) : CxCode := cxVarAt dep dep1 (a * Nr + b)
               let aAt (dep a b : ℕ) : CxCode := cxVarAt dep dep2 (a * NI + b)
               let nuAt (dep a b : ℕ) : CxCode := cxVarAt dep depA (a * (2 * NI) + b)
               let trA : CxCode := cxSumList ((List.range NI).map (fun i => aAt depNu i i))
               let densA : ℕ := cAnd (cPosSemidef NI depNu aAt) (cAnd (cEq trA.1 cOne) (cEq trA.2 cZero))
               let eq14A : ℕ := cSatisfiesEq14Zero d r m depNu pAt aAt
               let tAt (dep a b : ℕ) : CxCode := cxVarAt dep depNu (a * (NJ * NJ) + b)
               let hjT := cMeetingHamOnI d r m (pAt depT)
               let extH (a b : ℕ) : CxCode := cxSub (cExtendChannelId d m (tAt depT) hjT a b) (hjT a b)
               let tM := cConst (codeNatRat m)
               let nuDiff0 := cApplyUCPChoi NI (nuAt depT) extH 0 0
               let nuDiff1 := cApplyUCPChoi NI (nuAt depT) extH 1 1
               let nuLowering : ℕ :=
                 cForallN (2 * ((NJ * NJ) * (NJ * NJ)))
                   (cImp (cIsUCPChoi NJ NJ depT tAt)
                     (cAnd (cLe (cNeg tL) (cMul tM nuDiff0.1))
                           (cLe (cNeg tL) (cMul tM nuDiff1.1))))
               let admNu : ℕ := cAnd (cIsUCPChoi NI 2 depNu nuAt) nuLowering
               let xeNu := cEmbedTwoWindow d k m (xAt depNu)
               let xeHNu (a b : ℕ) : CxCode := cxConj (xeNu b a)
               let zNu := cTwoWindowZ d r k m (pAt depNu) (xAt depNu)
               let zHNu (a b : ℕ) : CxCode := cxConj (zNu b a)
               let mXX := cStateTensorChoi NI (aAt depNu) (nuAt depNu) (cMatMulEntry N2I xeHNu xeNu)
               let mZZ := cStateTensorChoi NI (aAt depNu) (nuAt depNu) (cMatMulEntry N2I zHNu zNu)
               let nuConcl : ℕ :=
                 cAnd (cPosDef2x2 (cScaledSubDiag s4Q2 s3QpL2 mXX))
                   (cAnd (cPosDef2x2 (cDiagSubScaled sQp3L2 s4L2 mXX))
                         (cPosDef2x2 (cDiagSubScaled sQmL2 s64 mZZ)))
               cImp (cAnd densA (cAnd eq14A admNu)) nuConcl) ↔
            ((IsDensityMatrix α ∧ SatisfiesEq14 d r m hr (le_of_lt hrm) pHat α 0 ∧
              AdmissibleNu d r m hr (le_of_lt hrm) pHat (l : ℝ) C_ν) →
              (stateTensorChoi α C_ν ((embedTwoWindow hkm X)ᴴ * embedTwoWindow hkm X) -
                (((tlParamA l q : ℝ) ^ 2 : ℝ) : ℂ) • 1).PosDef ∧
              ((((tlParamC l q : ℝ) ^ 2 : ℝ) : ℂ) • 1 -
                stateTensorChoi α C_ν ((embedTwoWindow hkm X)ᴴ * embedTwoWindow hkm X)).PosDef ∧
              ((((tlParamE l q : ℝ) ^ 2 : ℝ) : ℂ) • 1 -
                stateTensorChoi α C_ν ((twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X)ᴴ *
                  twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X)).PosDef)) := by
          intro va vnu α C_ν hA hNu
          let envN := prependVec vnu (prependVec va env2)
          have hXN : ∀ i j : Fin N2K, evalCx envN (cxVarAt depNu 0 (i.val * N2K + j.val)) =
              X ((twoCopyConfigEquiv d (2 * k + 1) hd0).symm i) ((twoCopyConfigEquiv d (2 * k + 1) hd0).symm j) := fun i j => by
            rw [evalCx_cxVarAt_outer (base := depA) (flat_bound_le (by dsimp only [depA, dep2, dep1]; omega) i j) vnu (prependVec va env2),
                evalCx_cxVarAt_outer (base := dep2) (flat_bound_le (by dsimp only [dep2, dep1]; omega) i j) va env2]
            exact hX2 i j
          have hPN : ∀ i j : Fin Nr, evalCx envN (cxVarAt depNu dep1 (i.val * Nr + j.val)) =
              pHat (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
            rw [evalCx_cxVarAt_outer (base := depA) (flat_bound_le (by dsimp only [depA, dep2]; omega) i j) vnu (prependVec va env2),
                evalCx_cxVarAt_outer (base := dep2) (flat_bound_le (by dsimp only [dep2]; omega) i j) va env2]
            exact hP2 i j
          rw [holdsCode_cImp]
          refine imp_congr ?_ ?_
          · -- `densA ∧ eq14A ∧ admNu`
            have hdensA : holdsCode envN (cAnd
                (cPosSemidef NI depNu (fun dep a b => cxVarAt dep dep2 (a * NI + b)))
                (cAnd (cEq (cxSumList ((List.range NI).map (fun i => cxVarAt depNu dep2 (i * NI + i)))).1 cOne)
                      (cEq (cxSumList ((List.range NI).map (fun i => cxVarAt depNu dep2 (i * NI + i)))).2 cZero))) ↔
                IsDensityMatrix α := by
              unfold IsDensityMatrix
              rw [holdsCode_cAnd, holdsCode_cPosSemidef NI depNu _ envN (fun w i j =>
                evalCx_cxVarAt_outer (base := depNu) (flat_bound_le (by dsimp only [depNu, depA]; omega) i j) w envN)]
              have hM : Matrix.of (fun i j : Fin NI => evalCx envN (cxVarAt depNu dep2 (i.val * NI + j.val))) =
                  Matrix.submatrix α finFunctionFinEquiv.symm finFunctionFinEquiv.symm := by ext i j; exact hA i j
              rw [hM]
              have hpsd : (Matrix.submatrix α finFunctionFinEquiv.symm finFunctionFinEquiv.symm).PosSemidef ↔ α.PosSemidef :=
                ⟨fun h => (show Matrix.submatrix (Matrix.submatrix α finFunctionFinEquiv.symm finFunctionFinEquiv.symm) finFunctionFinEquiv finFunctionFinEquiv = α by ext a b; simp) ▸ h.submatrix finFunctionFinEquiv,
                 fun h => h.submatrix finFunctionFinEquiv.symm⟩
              have htr : holdsCode envN (cAnd
                  (cEq (cxSumList ((List.range NI).map (fun i => cxVarAt depNu dep2 (i * NI + i)))).1 cOne)
                  (cEq (cxSumList ((List.range NI).map (fun i => cxVarAt depNu dep2 (i * NI + i)))).2 cZero)) ↔
                  Matrix.trace α = 1 := by
                simp only [holdsCode_cAnd, holdsCode_cEq, evalTerm_cOne, evalTerm_cZero]
                have htrA : evalCx envN (cxSumList ((List.range NI).map (fun i => cxVarAt depNu dep2 (i * NI + i)))) =
                    Matrix.trace α := by
                  unfold Matrix.trace Matrix.diag
                  rw [evalCx_cxSumList, List.map_map, list_map_range_sum, ← Equiv.sum_comp finFunctionFinEquiv.symm]
                  exact Finset.sum_congr rfl (fun i _ => hA i i)
                rw [← htrA]
                exact ⟨fun ⟨h1, h2⟩ => Complex.ext h1 h2, fun h => ⟨congrArg Complex.re h, congrArg Complex.im h⟩⟩
              exact and_congr hpsd htr
            have heq14A := holdsCode_cSatisfiesEq14Zero (d := d) (r := r) (m := m) (dep := depNu)
              hd0 hr (le_of_lt hrm) envN
              (fun dep a b => cxVarAt dep dep1 (a * Nr + b))
              (fun dep a b => cxVarAt dep dep2 (a * NI + b)) pHat α
              (fun w i j => by rw [evalCx_cxVarAt_outer (base := depNu) (flat_bound_le (by dsimp only [depNu, depA, dep2, Nr]; omega) i j) w envN]; exact hPN i j)
              (fun w i j => by rw [evalCx_cxVarAt_outer (base := depNu) (flat_bound_le (by dsimp only [depNu, depA, NI, lenI]; omega) i j) w envN]; exact hA i j)
            have hucpNu := holdsCode_cIsUCPChoi (Nin := NI) (Nout := 2) (dep := depNu)
              hNI_pos finFunctionFinEquiv (Equiv.refl (Fin 2)) envN
              (fun dep a b => cxVarAt dep depA (a * (2 * NI) + b)) C_ν hNu
              (fun w p q => evalCx_cxVarAt_outer (base := depNu) (flat_bound_le (by dsimp only [depNu]; omega) p q) w envN)
            have hlow : holdsCode envN
                (cForallN (2 * ((NJ * NJ) * (NJ * NJ)))
                  (cImp (cIsUCPChoi NJ NJ depT (fun dep a b => cxVarAt dep depNu (a * (NJ * NJ) + b)))
                    (cAnd
                      (cLe (cNeg (cConst (codeRat l)))
                        (cMul (cConst (codeNatRat m))
                          (cApplyUCPChoi NI (fun a b => cxVarAt depT depA (a * (2 * NI) + b))
                            (fun a b => cxSub (cExtendChannelId d m (fun i j => cxVarAt depT depNu (i * (NJ * NJ) + j))
                              (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j))) a b)
                              (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j)) a b)) 0 0).1))
                      (cLe (cNeg (cConst (codeRat l)))
                        (cMul (cConst (codeNatRat m))
                          (cApplyUCPChoi NI (fun a b => cxVarAt depT depA (a * (2 * NI) + b))
                            (fun a b => cxSub (cExtendChannelId d m (fun i j => cxVarAt depT depNu (i * (NJ * NJ) + j))
                              (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j))) a b)
                              (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j)) a b)) 1 1).1))))) ↔
                ∀ (i : Fin 2) (C_T : ChoiMatrix (Fin (2 * m + 1) → Fin d) (Fin (2 * m + 1) → Fin d)),
                  IsUCPChoi C_T →
                  -((l : ℝ) / (m : ℝ)) ≤
                    (applyUCPChoi C_ν (extendChannelId C_T (meetingHamOnI d r m hr (le_of_lt hrm) pHat) -
                      meetingHamOnI d r m hr (le_of_lt hrm) pHat) i i).re := by
              rw [holdsCode_cForallN]
              have hT_body : ∀ (vt : Fin (2 * ((NJ * NJ) * (NJ * NJ))) → ℝ)
                  (C_T : ChoiMatrix (Fin (2 * m + 1) → Fin d) (Fin (2 * m + 1) → Fin d)),
                  (∀ p q : Fin (NJ * NJ), evalCx (prependVec vt envN) (cxVarAt depT depNu (p.val * (NJ * NJ) + q.val)) =
                    C_T (eT.symm p) (eT.symm q)) →
                  (holdsCode (prependVec vt envN)
                    (cImp (cIsUCPChoi NJ NJ depT (fun dep a b => cxVarAt dep depNu (a * (NJ * NJ) + b)))
                      (cAnd
                        (cLe (cNeg (cConst (codeRat l)))
                          (cMul (cConst (codeNatRat m))
                            (cApplyUCPChoi NI (fun a b => cxVarAt depT depA (a * (2 * NI) + b))
                              (fun a b => cxSub (cExtendChannelId d m (fun i j => cxVarAt depT depNu (i * (NJ * NJ) + j))
                                (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j))) a b)
                                (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j)) a b)) 0 0).1))
                        (cLe (cNeg (cConst (codeRat l)))
                          (cMul (cConst (codeNatRat m))
                            (cApplyUCPChoi NI (fun a b => cxVarAt depT depA (a * (2 * NI) + b))
                              (fun a b => cxSub (cExtendChannelId d m (fun i j => cxVarAt depT depNu (i * (NJ * NJ) + j))
                                (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j))) a b)
                                (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j)) a b)) 1 1).1)))) ↔
                  (IsUCPChoi C_T → ∀ i : Fin 2,
                    -((l : ℝ) / (m : ℝ)) ≤
                      (applyUCPChoi C_ν (extendChannelId C_T (meetingHamOnI d r m hr (le_of_lt hrm) pHat) -
                        meetingHamOnI d r m hr (le_of_lt hrm) pHat) i i).re)) := by
                intro vt C_T hCT
                let envT := prependVec vt envN
                have hPT : ∀ i j : Fin Nr, evalCx envT (cxVarAt depT dep1 (i.val * Nr + j.val)) =
                    pHat (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
                  rw [evalCx_cxVarAt_outer (base := depNu) (flat_bound_le (by dsimp only [depNu, depA, dep2]; omega) i j) vt envN]
                  exact hPN i j
                have hNuT : ∀ p q : Fin (2 * NI), evalCx envT (cxVarAt depT depA (p.val * (2 * NI) + q.val)) =
                    C_ν (eNu.symm p) (eNu.symm q) := fun p q => by
                  rw [evalCx_cxVarAt_outer (base := depNu) (flat_bound_le (by dsimp only [depNu]; omega) p q) vt envN]
                  exact hNu p q
                have hucpT := holdsCode_cIsUCPChoi (Nin := NJ) (Nout := NJ) (dep := depT)
                  hNJ_pos finFunctionFinEquiv finFunctionFinEquiv envT
                  (fun dep a b => cxVarAt dep depNu (a * (NJ * NJ) + b)) C_T hCT
                  (fun w p q => evalCx_cxVarAt_outer (base := depT) (flat_bound_le (by dsimp only [depT]; omega) p q) w envT)
                have hhjT := evalCx_cMeetingHamOnI hd0 hr (le_of_lt hrm) envT
                  (fun a b => cxVarAt depT dep1 (a * Nr + b)) pHat hPT
                have hextH : ∀ a b : Fin NI, evalCx envT
                    (cxSub (cExtendChannelId d m (fun i j => cxVarAt depT depNu (i * (NJ * NJ) + j))
                      (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j))) a.val b.val)
                      (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j)) a.val b.val)) =
                    (extendChannelId C_T (meetingHamOnI d r m hr (le_of_lt hrm) pHat) -
                      meetingHamOnI d r m hr (le_of_lt hrm) pHat) (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := fun a b => by
                  rw [evalCx_cxSub, evalCx_cExtendChannelId hd0 envT _ _ C_T _ hCT hhjT a b, hhjT a b]; rfl
                have happ0 := evalCx_cApplyUCPChoi hNI_pos finFunctionFinEquiv (Equiv.refl (Fin 2)) envT
                  (fun a b => cxVarAt depT depA (a * (2 * NI) + b))
                  (fun a b => cxSub (cExtendChannelId d m (fun i j => cxVarAt depT depNu (i * (NJ * NJ) + j))
                    (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j))) a b)
                    (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j)) a b)) C_ν _ hNuT hextH 0 0
                have happ1 := evalCx_cApplyUCPChoi hNI_pos finFunctionFinEquiv (Equiv.refl (Fin 2)) envT
                  (fun a b => cxVarAt depT depA (a * (2 * NI) + b))
                  (fun a b => cxSub (cExtendChannelId d m (fun i j => cxVarAt depT depNu (i * (NJ * NJ) + j))
                    (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j))) a b)
                    (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j)) a b)) C_ν _ hNuT hextH 1 1
                rw [holdsCode_cImp, hucpT]
                refine imp_congr_right fun _ => ?_
                simp only [holdsCode_cAnd, holdsCode_cLe, evalTerm_cNeg, evalTerm_cMul, evalTerm_cConst,
                  decodeRatCode_codeRat, codeNatRat_eq, Rat.cast_natCast, Fin.forall_fin_two]
                have h0re : evalTerm envT (cApplyUCPChoi NI (fun a b => cxVarAt depT depA (a * (2 * NI) + b))
                    (fun a b => cxSub (cExtendChannelId d m (fun i j => cxVarAt depT depNu (i * (NJ * NJ) + j))
                      (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j))) a b)
                      (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j)) a b)) 0 0).1 =
                    (applyUCPChoi C_ν (extendChannelId C_T (meetingHamOnI d r m hr (le_of_lt hrm) pHat) -
                      meetingHamOnI d r m hr (le_of_lt hrm) pHat) 0 0).re := congrArg Complex.re happ0
                have h1re : evalTerm envT (cApplyUCPChoi NI (fun a b => cxVarAt depT depA (a * (2 * NI) + b))
                    (fun a b => cxSub (cExtendChannelId d m (fun i j => cxVarAt depT depNu (i * (NJ * NJ) + j))
                      (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j))) a b)
                      (cMeetingHamOnI d r m (fun i j => cxVarAt depT dep1 (i * Nr + j)) a b)) 1 1).1 =
                    (applyUCPChoi C_ν (extendChannelId C_T (meetingHamOnI d r m hr (le_of_lt hrm) pHat) -
                      meetingHamOnI d r m hr (le_of_lt hrm) pHat) 1 1).re := congrArg Complex.re happ1
                rw [h0re, h1re, ← neg_div, div_le_iff₀ hmR, div_le_iff₀ hmR]
                constructor <;> (rintro ⟨h0, h1⟩; exact ⟨by linarith, by linarith⟩)
              constructor
              · intro hall i C_T hCT
                let MT : Matrix (Fin (NJ * NJ)) (Fin (NJ * NJ)) ℂ := fun p q => C_T (eT.symm p) (eT.symm q)
                exact (hT_body (packMatVec hNJ2_pos MT) C_T (fun p q =>
                  evalCx_packMatVec (base := depNu) hNJ2_pos MT envN p q)).mp (hall (packMatVec hNJ2_pos MT)) hCT i
              · intro hall vt
                let C_T : ChoiMatrix (Fin (2 * m + 1) → Fin d) (Fin (2 * m + 1) → Fin d) :=
                  fun p q => unpackMatVec vt (eT p) (eT q)
                exact (hT_body vt C_T (fun p q => by
                  rw [evalCx_unpackMatVec (base := depNu) vt envN p q]; simp [C_T])).mpr (fun hCT i => hall i C_T hCT)
            unfold AdmissibleNu
            rw [holdsCode_cAnd]
            refine and_congr hdensA ?_
            rw [holdsCode_cAnd]
            refine and_congr heq14A ?_
            rw [holdsCode_cAnd]
            exact and_congr hucpNu hlow
          · -- `nuConcl ↔ 3 PosDef 2×2 bounds`
            have hxe := evalCx_cEmbedTwoWindow hd0 hkm envN (fun a b => cxVarAt depNu 0 (a * N2K + b)) X hXN
            have hxeH : ∀ i j : Fin N2I, evalCx envN (cxConj (cEmbedTwoWindow d k m (fun a b => cxVarAt depNu 0 (a * N2K + b)) j.val i.val)) =
                (embedTwoWindow hkm X)ᴴ (e2.symm i) (e2.symm j) := fun i j => by
              rw [evalCx_cxConj, hxe j i]; rfl
            have hz := evalCx_cTwoWindowZ hd0 hr (le_of_lt hrm) hkm envN
              (fun a b => cxVarAt depNu dep1 (a * Nr + b)) (fun a b => cxVarAt depNu 0 (a * N2K + b)) pHat X hPN hXN
            have hzH : ∀ i j : Fin N2I, evalCx envN (cxConj (cTwoWindowZ d r k m (fun a b => cxVarAt depNu dep1 (a * Nr + b))
                (fun a b => cxVarAt depNu 0 (a * N2K + b)) j.val i.val)) =
                (twoWindowZ d r k m hr (le_of_lt hrm) hkm pHat X)ᴴ (e2.symm i) (e2.symm j) := fun i j => by
              rw [evalCx_cxConj, hz j i]; rfl
            have hmXX := evalCx_cStateTensorChoi hd0 envN
              (fun a b => cxVarAt depNu dep2 (a * NI + b))
              (fun a b => cxVarAt depNu depA (a * (2 * NI) + b)) _ α C_ν _ hA hNu
              (evalCx_cMatMulEntry_general e2 envN
                (fun a b => cxConj (cEmbedTwoWindow d k m (fun i j => cxVarAt depNu 0 (i * N2K + j)) b a))
                (cEmbedTwoWindow d k m (fun i j => cxVarAt depNu 0 (i * N2K + j))) _ _ hxeH hxe)
            have hmZZ := evalCx_cStateTensorChoi hd0 envN
              (fun a b => cxVarAt depNu dep2 (a * NI + b))
              (fun a b => cxVarAt depNu depA (a * (2 * NI) + b)) _ α C_ν _ hA hNu
              (evalCx_cMatMulEntry_general e2 envN
                (fun a b => cxConj (cTwoWindowZ d r k m (fun i j => cxVarAt depNu dep1 (i * Nr + j))
                  (fun i j => cxVarAt depNu 0 (i * N2K + j)) b a))
                (cTwoWindowZ d r k m (fun i j => cxVarAt depNu dep1 (i * Nr + j))
                  (fun i j => cxVarAt depNu 0 (i * N2K + j))) _ _ hzH hz)
            rw [holdsCode_cAnd]
            refine and_congr ?_ ?_
            · rw [evalTerm_cScaledSubDiag_posDef_iff envN _ hmXX h4q2_pos
                (by simp [evalTerm_cMul, evalTerm_cConst, decodeRatCode_codeRat, codeNatRat_eq])
                (c2 := (3 * (q : ℝ) + (l : ℝ)) * (3 * (q : ℝ) + (l : ℝ)))
                (by simp [evalTerm_cMul, evalTerm_cAdd, evalTerm_cConst, decodeRatCode_codeRat, codeNatRat_eq]),
                ha_sq]
            · rw [holdsCode_cAnd]
              refine and_congr ?_ ?_
              · rw [evalTerm_cDiagSubScaled_posDef_iff envN _ hmXX h4l2_pos
                  (by simp [evalTerm_cMul, evalTerm_cConst, decodeRatCode_codeRat, codeNatRat_eq])
                  (c2 := ((q : ℝ) + 3 * (l : ℝ)) * ((q : ℝ) + 3 * (l : ℝ)))
                  (by simp [evalTerm_cMul, evalTerm_cAdd, evalTerm_cConst, decodeRatCode_codeRat, codeNatRat_eq]),
                  hc_sq]
              · rw [evalTerm_cDiagSubScaled_posDef_iff envN _ hmZZ h64_pos
                  (by simp [evalTerm_cConst, decodeRatCode_codeRat, codeNatRat_eq])
                  (c2 := ((q : ℝ) - (l : ℝ)) * ((q : ℝ) - (l : ℝ)))
                  (by simp [evalTerm_cMul, evalTerm_cSub, evalTerm_cConst, decodeRatCode_codeRat]),
                  he_sq]
        constructor
        · intro hall α C_ν hA_d hA_14 hNu_a
          let MA : Matrix (Fin NI) (Fin NI) ℂ := fun i j => α (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)
          let MNu : Matrix (Fin (2 * NI)) (Fin (2 * NI)) ℂ := fun p q => C_ν (eNu.symm p) (eNu.symm q)
          let va := packMatVec hNI_pos MA
          let vnu := packMatVec h2NI_pos MNu
          have hstep := hall va
          rw [holdsCode_cForallN] at hstep
          have hA_ev : ∀ i j : Fin NI, evalCx (prependVec vnu (prependVec va env2)) (cxVarAt depNu dep2 (i.val * NI + j.val)) =
              α (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
            rw [evalCx_cxVarAt_outer (base := depA) (flat_bound_le (by dsimp only [depA]; omega) i j) vnu (prependVec va env2)]
            exact evalCx_packMatVec (base := dep2) hNI_pos MA env2 i j
          have hNu_ev : ∀ p q : Fin (2 * NI), evalCx (prependVec vnu (prependVec va env2)) (cxVarAt depNu depA (p.val * (2 * NI) + q.val)) =
              C_ν (eNu.symm p) (eNu.symm q) := fun p q =>
            evalCx_packMatVec (base := depA) h2NI_pos MNu (prependVec va env2) p q
          exact (hnu_body va vnu α C_ν hA_ev hNu_ev).mp (hstep vnu) ⟨hA_d, hA_14, hNu_a⟩
        · intro hall va
          rw [holdsCode_cForallN]
          intro vnu
          let α : LocalObs d lenI := fun σ τ => unpackMatVec va (finFunctionFinEquiv σ) (finFunctionFinEquiv τ)
          let C_ν : ChoiMatrix (Fin lenI → Fin d) (Fin 2) := fun p q => unpackMatVec vnu (eNu p) (eNu q)
          have hA_ev : ∀ i j : Fin NI, evalCx (prependVec vnu (prependVec va env2)) (cxVarAt depNu dep2 (i.val * NI + j.val)) =
              α (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
            rw [evalCx_cxVarAt_outer (base := depA) (flat_bound_le (by dsimp only [depA]; omega) i j) vnu (prependVec va env2),
                evalCx_unpackMatVec (base := dep2) va env2 i j]
            simp [α]
          have hNu_ev : ∀ p q : Fin (2 * NI), evalCx (prependVec vnu (prependVec va env2)) (cxVarAt depNu depA (p.val * (2 * NI) + q.val)) =
              C_ν (eNu.symm p) (eNu.symm q) := fun p q => by
            rw [evalCx_unpackMatVec (base := depA) vnu (prependVec va env2) p q]
            simp [C_ν]
          exact (hnu_body va vnu α C_ν hA_ev hNu_ev).mpr (fun ⟨h1, h2, h3⟩ => hall α C_ν h1 h2 h3)
    -- Assemble the outer `∃ X, ∀ pHat` quantifiers using `hbody_iff`!
    let eK := twoCopyConfigEquiv d (2 * k + 1) hd0
    unfold encodeThresholdLowerBody
    dsimp only
    rw [holdsCode_cExistsN]
    constructor
    · rintro ⟨vx, hx⟩
      let X : TwoCopyObs d (2 * k + 1) := fun σ τ => unpackMatVec vx (eK σ) (eK τ)
      refine ⟨X, fun pHat hmem hpH => ?_⟩
      rw [holdsCode_cForallN] at hx
      let MP : Matrix (Fin Nr) (Fin Nr) ℂ := fun i j => pHat (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)
      let vp := packMatVec hNr_pos MP
      let env2 := prependVec vp (prependVec vx (fun _ => 0))
      have hX2 : ∀ i j : Fin N2K, evalCx env2 (cxVarAt dep2 0 (i.val * N2K + j.val)) =
          X (eK.symm i) (eK.symm j) := fun i j => by
        rw [evalCx_cxVarAt_outer (base := dep1) (flat_bound_le (by dsimp only [dep1]; omega) i j) vp (prependVec vx (fun _ => 0)),
            show dep1 = 0 + 2 * (N2K * N2K) from (zero_add _).symm,
            evalCx_unpackMatVec (base := 0) vx (fun _ => 0) i j]
        simp [X]
      have hP2 : ∀ i j : Fin Nr, evalCx env2 (cxVarAt dep2 dep1 (i.val * Nr + j.val)) =
          pHat (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j =>
        evalCx_packMatVec (base := dep1) hNr_pos MP (prependVec vx (fun _ => 0)) i j
      obtain ⟨hguard_iff, heta_iff, hnu_iff⟩ := hbody_iff env2 X pHat hX2 hP2
      have hstep := hx vp
      rw [holdsCode_cImp] at hstep
      have hres := hstep (hguard_iff.mpr ⟨hmem, hpH⟩)
      rw [holdsCode_cAnd] at hres
      exact ⟨heta_iff.mp hres.1, hnu_iff.mp hres.2⟩
    · rintro ⟨X, hX⟩
      let MX : Matrix (Fin N2K) (Fin N2K) ℂ := fun i j => X (eK.symm i) (eK.symm j)
      let vx := packMatVec hN2K_pos MX
      refine ⟨vx, ?_⟩
      rw [holdsCode_cForallN]
      intro vp
      let env2 := prependVec vp (prependVec vx (fun _ => 0))
      let pHat : LocalObs d r := fun σ τ => unpackMatVec vp (finFunctionFinEquiv σ) (finFunctionFinEquiv τ)
      have hX2 : ∀ i j : Fin N2K, evalCx env2 (cxVarAt dep2 0 (i.val * N2K + j.val)) =
          X (eK.symm i) (eK.symm j) := fun i j => by
        rw [evalCx_cxVarAt_outer (base := dep1) (flat_bound_le (by dsimp only [dep1]; omega) i j) vp (prependVec vx (fun _ => 0)),
            show dep1 = 0 + 2 * (N2K * N2K) from (zero_add _).symm]
        exact evalCx_packMatVec (base := 0) hN2K_pos MX (fun _ => 0) i j
      have hP2 : ∀ i j : Fin Nr, evalCx env2 (cxVarAt dep2 dep1 (i.val * Nr + j.val)) =
          pHat (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
        rw [evalCx_unpackMatVec (base := dep1) vp (prependVec vx (fun _ => 0)) i j]
        simp [pHat]
      obtain ⟨hguard_iff, heta_iff, hnu_iff⟩ := hbody_iff env2 X pHat hX2 hP2
      rw [holdsCode_cImp]
      intro hgp
      rw [holdsCode_cAnd]
      obtain ⟨hmem, hpH⟩ := hguard_iff.mp hgp
      obtain ⟨heta, hnu⟩ := hX pHat hmem hpH
      exact ⟨heta_iff.mpr heta, hnu_iff.mpr hnu⟩
  · have hcond : (decide (2 ≤ d) && decide (1 ≤ r) && decide (r < m) && decide (k ≤ m) &&
        decide (0 < l) && decide (0 < q) && isPosLtRatCodeBool (codeRat l) (codeRat q)) = false := by
      cases h1 : decide (2 ≤ d) <;> cases h2 : decide (1 ≤ r) <;> cases h3 : decide (r < m) <;>
        cases h4 : decide (k ≤ m) <;> cases h5 : decide (0 < l) <;> cases h6 : decide (0 < q) <;>
        cases h7 : isPosLtRatCodeBool (codeRat l) (codeRat q)
      all_goals try rfl
      have hl' : 0 < l := of_decide_eq_true h5
      have hq' : 0 < q := of_decide_eq_true h6
      rw [isPosLtRatCodeBool_codeRat hl' hq'] at h7
      exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3,
        of_decide_eq_true h4, hl', of_decide_eq_true h7⟩ hguard
    rw [if_neg (by rw [hcond]; decide)]
    simp only [Option.map_none, reduceCtorEq, false_and, exists_false, false_iff]
    rintro ⟨hd, hr, hrm, hkm, hl, hlq, _⟩
    exact hguard ⟨hd, hr, hrm, hkm, hl, hlq⟩

end UniqueGroundState1DSpectralGap
