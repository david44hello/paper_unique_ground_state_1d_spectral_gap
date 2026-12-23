-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.Windows
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 5: periodic circuits and doubling do not change the first spacing

Proof of `thm_5_0_circuit_ring_unitary_conjugacy` and
`thm_5_0_circuit_ring_gap_proof` on rings of `L ≥ 3` blocks: causal-cone locality of
`PeriodicCircuit`, unitary conjugation to the doubled ring Hamiltonian up to scalar shift,
and exact preservation of the first spectral spacing under doubling. -/

private theorem nat_mod_add_cancel {n k a c : ℕ} (hn : 0 < n)
    (h : (k + a) % n = (k + c) % n) : a % n = c % n := by
  have h1 : (k % n + a % n) % n = (k % n + c % n) % n := by
    simpa [Nat.add_mod_mod, Nat.mod_add_mod] using h
  set x := k % n; set y := a % n; set z := c % n
  have hx : x < n := Nat.mod_lt _ hn
  have hy : y < n := Nat.mod_lt _ hn
  have hz : z < n := Nat.mod_lt _ hn
  have hstep : ∀ u < n, (x + u) % n = if x + u < n then x + u else x + u - n := by
    intro u hu
    split_ifs with hc
    · exact Nat.mod_eq_of_lt hc
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hstep y hy, hstep z hz] at h1
  split_ifs at h1 <;> omega

/-! ### Part 1: Hermitian spectral invariance (unitary similarity, reindex, shift, doubling) -/

private theorem hermitian_eigenvalues₀_eq_of_charpoly_eq
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hcard : Fintype.card ι = Fintype.card κ)
    (hcp : A.charpoly = B.charpoly) :
    ∀ i : Fin (Fintype.card ι),
      hA.eigenvalues₀ i = hB.eigenvalues₀ ⟨i.val, hcard ▸ i.isLt⟩ := by
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hcp]
  intro i
  have hi' : i.val < Fintype.card κ := hcard ▸ i.isLt
  have hget := congrArg (fun l : List ℝ => l[i.val]?) hlist
  simp only [List.getElem?_ofFn, i.isLt, hi', ↓reduceDIte, Option.some.injEq] at hget
  exact hget

private theorem hermitian_eigenvalues₀_conj_unitary
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A U : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (_hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hB : (U * A * Uᴴ).IsHermitian) :
    hB.eigenvalues₀ = hA.eigenvalues₀ := by
  have hcp : (U * A * Uᴴ).charpoly = A.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  ext i
  exact hermitian_eigenvalues₀_eq_of_charpoly_eq hB hA rfl hcp i

private theorem hermitian_eigenvalues₀_reindex
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hB : (Matrix.reindex e e A).IsHermitian) :
    ∀ i : Fin (Fintype.card ι),
      hA.eigenvalues₀ i = hB.eigenvalues₀ ⟨i.val, (Fintype.card_congr e) ▸ i.isLt⟩ := by
  have hcp : A.charpoly = (Matrix.reindex e e A).charpoly := (Matrix.charpoly_reindex e A).symm
  exact hermitian_eigenvalues₀_eq_of_charpoly_eq hA hB (Fintype.card_congr e) hcp

private theorem hermitian_eigenvalues₀_sub_real_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℝ)
    (hB : (A - (c : ℂ) • 1).IsHermitian) :
    ∀ i : Fin (Fintype.card ι),
      hB.eigenvalues₀ i = hA.eigenvalues₀ i - c := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hconj : A - (c : ℂ) • 1 =
      U * Matrix.diagonal (fun j => ((hA.eigenvalues j - c : ℝ) : ℂ)) * Uᴴ := by
    calc
      A - (c : ℂ) • 1
          = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ -
              U * ((c : ℂ) • (1 : Matrix ι ι ℂ)) * Uᴴ := by
            conv_lhs => rw [hspec]
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
      _ = U * (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) - (c : ℂ) • 1) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * Matrix.diagonal (fun j => ((hA.eigenvalues j - c : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun j => ((hA.eigenvalues j - c : ℝ) : ℂ))
  have hcp_eq : (A - (c : ℂ) • 1).charpoly = D.charpoly := by
    rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  have hcp_D : D.charpoly = ∏ i : Fin (Fintype.card ι),
      (Polynomial.X - Polynomial.C (((hA.eigenvalues₀ i - c : ℝ) : ℂ))) := by
    rw [Matrix.charpoly_diagonal]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    rw [← Fintype.prod_equiv e.symm _ (fun i =>
      Polynomial.X - Polynomial.C (((hA.eigenvalues₀ i - c : ℝ) : ℂ)))]
    intro j
    simp [Matrix.IsHermitian.eigenvalues, e]
  have hroots : (A - (c : ℂ) • 1).charpoly.roots =
      Multiset.map (fun i => (((hA.eigenvalues₀ i - c : ℝ) : ℂ))) Finset.univ.val := by
    rw [hcp_eq, hcp_D,
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _))]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hanti : Antitone (fun i => hA.eigenvalues₀ i - c) :=
    fun i j hij => sub_le_sub_right (hA.eigenvalues₀_antitone hij) c
  have hlist : List.ofFn hB.eigenvalues₀ = List.ofFn (fun i => hA.eigenvalues₀ i - c) := by
    rw [← hB.sort_roots_charpoly_eq_eigenvalues₀, hroots, Multiset.map_map]
    have hmap : Multiset.map (RCLike.re ∘ fun i : Fin (Fintype.card ι) => ((hA.eigenvalues₀ i - c : ℝ) : ℂ))
        Finset.univ.val = ↑(List.ofFn (fun i => hA.eigenvalues₀ i - c)) := by
      rw [Fin.univ_val_map]
      congr 1
    rw [hmap, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  intro i
  have hget := congrArg (fun l : List ℝ => l[i.val]?) hlist
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
  exact hget

/-- The doubled Hamiltonian `H ⊗ 1 + 1 ⊗ H̄` on `ι × ι` has first spectral spacing equal to
the first spectral spacing of `H`. -/
private theorem doubled_matrix_gap_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    let Hdbl : Matrix (ι × ι) (ι × ι) ℂ :=
      fun p q => (if p.2 = q.2 then H p.1 q.1 else 0) +
                 (if p.1 = q.1 then star (H p.2 q.2) else 0)
    ∃ (hDbl : Hdbl.IsHermitian),
      hDbl.eigenvalues₀ ⟨Fintype.card (ι × ι) - 2, by
        rw [Fintype.card_prod]; have h4 := Nat.mul_le_mul hcard hcard; omega⟩ -
      hDbl.eigenvalues₀ ⟨Fintype.card (ι × ι) - 1, by
        rw [Fintype.card_prod]; have h4 := Nat.mul_le_mul hcard hcard; omega⟩ =
      hH.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ -
      hH.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩ := by
  intro Hdbl
  have hDbl : Hdbl.IsHermitian := by
    ext p q
    change star (Hdbl q p) = Hdbl p q
    simp only [Hdbl, star_add]
    congr 1
    · split_ifs with h1 h2 h2
      · have hE := congrFun (congrFun hH.eq p.1) q.1
        simpa [Matrix.conjTranspose_apply] using hE
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · exact star_zero ℂ
    · split_ifs with h1 h2 h2
      · have hE := congrFun (congrFun hH.eq p.2) q.2
        simpa [Matrix.conjTranspose_apply] using congrArg star hE
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · exact star_zero ℂ
  refine ⟨hDbl, ?_⟩
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  let V : Matrix (ι × ι) (ι × ι) ℂ := fun p q => U p.1 q.1 * star (U p.2 q.2)
  have hV2 : Vᴴ * V = 1 := by
    ext p q
    rw [Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply]
    rw [Fintype.sum_prod_type]
    dsimp only [V]
    simp only [Matrix.one_apply, Prod.ext_iff]
    have hfactor :
        ∑ a : ι, ∑ b : ι, star (U a p.1 * star (U b p.2)) * (U a q.1 * star (U b q.2)) =
        (∑ a : ι, star (U a p.1) * U a q.1) * (∑ b : ι, U b p.2 * star (U b q.2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [star_mul, star_star]
      ring
    rw [hfactor]
    have h1 : (∑ a : ι, star (U a p.1) * U a q.1) = if p.1 = q.1 then 1 else 0 := by
      have := congrFun (congrFun hU2 p.1) q.1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    have h2 : (∑ b : ι, U b p.2 * star (U b q.2)) = if p.2 = q.2 then 1 else 0 := by
      have h0 := congrArg star (congrFun (congrFun hU2 p.2) q.2)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        star_sum, star_mul, star_star] at h0
      have hite : star (if p.2 = q.2 then (1 : ℂ) else 0) = if p.2 = q.2 then 1 else 0 := by
        split_ifs <;> simp
      rw [hite] at h0
      rw [← h0]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    rw [h1, h2]
    by_cases h1e : p.1 = q.1 <;> by_cases h2e : p.2 = q.2 <;> simp [h1e, h2e]
  let D : Matrix (ι × ι) (ι × ι) ℂ :=
    Matrix.diagonal (fun p => ((hH.eigenvalues p.1 + hH.eigenvalues p.2 : ℝ) : ℂ))
  have hconj : Hdbl = V * D * Vᴴ := by
    ext p q
    change Hdbl p q = ((V * D) * Vᴴ) p q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hstep : ∀ a b : ι,
        (V * D) p (a, b) * Vᴴ (a, b) q =
        (∑ c : ι, ∑ d : ι, U p.1 c * star (U p.2 d) *
          if (c, d) = (a, b) then ((hH.eigenvalues c + hH.eigenvalues d : ℝ) : ℂ) else 0) *
        star (U q.1 a * star (U q.2 b)) := by
      intro a b
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply]
      dsimp only [V, D]
      simp_rw [Matrix.diagonal_apply]
    simp_rw [hstep]
    dsimp only [Hdbl]
    have hdiag_sum :
        ∑ a : ι, ∑ b : ι,
          (∑ c : ι, ∑ d : ι, U p.1 c * star (U p.2 d) *
            if (c, d) = (a, b) then ((hH.eigenvalues c + hH.eigenvalues d : ℝ) : ℂ) else 0) *
          star (U q.1 a * star (U q.2 b)) =
        ∑ a : ι, ∑ b : ι,
          (U p.1 a * star (U q.1 a) * (hH.eigenvalues a : ℂ)) * (star (U p.2 b) * U q.2 b) +
        ∑ a : ι, ∑ b : ι,
          (U p.1 a * star (U q.1 a)) * (star (U p.2 b) * U q.2 b * (hH.eigenvalues b : ℂ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      have hinner :
          (∑ c : ι, ∑ d : ι, U p.1 c * star (U p.2 d) *
            if (c, d) = (a, b) then ((hH.eigenvalues c + hH.eigenvalues d : ℝ) : ℂ) else 0) =
          U p.1 a * star (U p.2 b) * ((hH.eigenvalues a + hH.eigenvalues b : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro d _ hd; simp [hd]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro c _ hc
          refine Finset.sum_eq_zero (fun d _ => ?_)
          simp [hc]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hinner, star_mul, star_star, Complex.ofReal_add]
      ring
    rw [hdiag_sum]
    have hH1 : ∑ a : ι, U p.1 a * star (U q.1 a) * (hH.eigenvalues a : ℂ) = H p.1 q.1 := by
      have := congrFun (congrFun hspec p.1) q.1
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Function.comp_def] at this
      rw [this]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_eq_single a]
      · simp [mul_comm, mul_left_comm, mul_assoc]
      · intro c _ hc; simp [hc]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hH2 : ∑ b : ι, star (U p.2 b) * U q.2 b * (hH.eigenvalues b : ℂ) = star (H p.2 q.2) := by
      have := congrArg star (congrFun (congrFun hspec p.2) q.2)
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Function.comp_def, star_sum, star_mul, star_star] at this
      rw [this]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_eq_single b]
      · simp [RCLike.star_def, RCLike.conj_ofReal, mul_comm, mul_left_comm, mul_assoc]
      · intro c _ hc; simp [hc]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hId1 : ∑ a : ι, U p.1 a * star (U q.1 a) = if p.1 = q.1 then 1 else 0 := by
      have := congrFun (congrFun hU1 p.1) q.1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    have hId2 : ∑ b : ι, star (U p.2 b) * U q.2 b = if p.2 = q.2 then 1 else 0 := by
      have h0 := congrArg star (congrFun (congrFun hU1 p.2) q.2)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        star_sum, star_mul, star_star] at h0
      have hite : star (if p.2 = q.2 then (1 : ℂ) else 0) = if p.2 = q.2 then 1 else 0 := by
        split_ifs <;> simp
      rw [hite] at h0
      rw [← h0]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    have hterm1 :
        ∑ a : ι, ∑ b : ι, (U p.1 a * star (U q.1 a) * (hH.eigenvalues a : ℂ)) *
          (star (U p.2 b) * U q.2 b) = if p.2 = q.2 then H p.1 q.1 else 0 := by
      rw [← Finset.sum_mul_sum, hH1, hId2]
      split_ifs <;> simp
    have hterm2 :
        ∑ a : ι, ∑ b : ι, (U p.1 a * star (U q.1 a)) *
          (star (U p.2 b) * U q.2 b * (hH.eigenvalues b : ℂ)) =
        if p.1 = q.1 then star (H p.2 q.2) else 0 := by
      rw [← Finset.sum_mul_sum, hId1, hH2]
      split_ifs <;> simp
    rw [hterm1, hterm2]
  have hcp : Hdbl.charpoly = D.charpoly := by
    rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV2, Matrix.one_mul]
  let M := Fintype.card ι
  let pairVal : Fin M × Fin M → ℝ := fun p => hH.eigenvalues₀ p.1 + hH.eigenvalues₀ p.2
  have hmult :
      Multiset.map hDbl.eigenvalues₀ Finset.univ.val =
      Multiset.map pairVal Finset.univ.val := by
    have hroots1 : Hdbl.charpoly.roots.map Complex.re =
        Multiset.map hDbl.eigenvalues₀ Finset.univ.val := by
      rw [hDbl.roots_charpoly_eq_eigenvalues₀, Multiset.map_map]
      simp [Function.comp_def]
    have hroots2 : D.charpoly.roots.map Complex.re =
        Multiset.map pairVal Finset.univ.val := by
      rw [Matrix.charpoly_diagonal,
        Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _))]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
        Function.comp_def, Complex.ofReal_re]
      let e := (Fintype.equivOfCardEq (Fintype.card_fin M)).symm
      let e2 : ι × ι ≃ Fin M × Fin M := Equiv.prodCongr e e
      have hmap : Multiset.map (fun p : ι × ι => hH.eigenvalues p.1 + hH.eigenvalues p.2) Finset.univ.val =
          Multiset.map pairVal (Multiset.map e2 Finset.univ.val) := by
        rw [Multiset.map_map]; rfl
      rw [hmap]
      have huniv : Multiset.map e2 Finset.univ.val = Finset.univ.val := by
        have h := Finset.map_univ_equiv e2
        simpa [Finset.map_val] using congrArg Finset.val h
      rw [huniv]
    rw [← hroots1, hcp, hroots2]
  let i1 : Fin M := ⟨M - 1, by omega⟩
  let i2 : Fin M := ⟨M - 2, by omega⟩
  have hi2_le_i1 : i2 ≤ i1 := by change M - 2 ≤ M - 1; omega
  have hμ_min : ∀ i : Fin M, hH.eigenvalues₀ i1 ≤ hH.eigenvalues₀ i := fun i =>
    hH.eigenvalues₀_antitone (by change i.val ≤ M - 1; omega)
  have hμ_sec : ∀ i : Fin M, i ≠ i1 → hH.eigenvalues₀ i2 ≤ hH.eigenvalues₀ i := fun i hi =>
    hH.eigenvalues₀_antitone (by
      have hne : i.val ≠ M - 1 := fun h => hi (Fin.ext h)
      change i.val ≤ M - 2; omega)
  have hN : Fintype.card (ι × ι) = M * M := Fintype.card_prod ι ι
  have hN4 : 4 ≤ Fintype.card (ι × ι) := by
    rw [hN]; exact Nat.mul_le_mul hcard hcard
  let k1 : Fin (Fintype.card (ι × ι)) := ⟨Fintype.card (ι × ι) - 1, by omega⟩
  let k2 : Fin (Fintype.card (ι × ι)) := ⟨Fintype.card (ι × ι) - 2, by omega⟩
  have hk_anti : ∀ k : Fin (Fintype.card (ι × ι)), hDbl.eigenvalues₀ k1 ≤ hDbl.eigenvalues₀ k := fun k =>
    hDbl.eigenvalues₀_antitone (by change k.val ≤ Fintype.card (ι × ι) - 1; omega)
  have hcount_lt : ∀ t : ℝ,
      (Finset.univ.filter (fun k : Fin (Fintype.card (ι × ι)) => hDbl.eigenvalues₀ k < t)).card =
      (Finset.univ.filter (fun p : Fin M × Fin M => pairVal p < t)).card := by
    intro t
    have h1 := congrArg (fun s : Multiset ℝ => (s.filter (· < t)).card) hmult
    simp only [Multiset.filter_map, Multiset.card_map] at h1
    simpa [Finset.filter_val, Finset.card_def] using h1
  have hval1 : hDbl.eigenvalues₀ k1 = pairVal (i1, i1) := by
    apply le_antisymm
    · by_contra hgt; push_neg at hgt
      have h0 := hcount_lt (hDbl.eigenvalues₀ k1)
      have hLHS : (Finset.univ.filter (fun k => hDbl.eigenvalues₀ k < hDbl.eigenvalues₀ k1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _; exact not_lt.mpr (hk_anti k)
      have hRHS : 1 ≤ (Finset.univ.filter (fun p : Fin M × Fin M => pairVal p < hDbl.eigenvalues₀ k1)).card :=
        Finset.one_le_card.mpr ⟨(i1, i1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
      omega
    · by_contra hlt; push_neg at hlt
      have h0 := hcount_lt (pairVal (i1, i1))
      have hLHS : 1 ≤ (Finset.univ.filter (fun k => hDbl.eigenvalues₀ k < pairVal (i1, i1))).card :=
        Finset.one_le_card.mpr ⟨k1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      have hRHS : (Finset.univ.filter (fun p : Fin M × Fin M => pairVal p < pairVal (i1, i1))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _; exact not_lt.mpr (add_le_add (hμ_min p.1) (hμ_min p.2))
      omega
  have hval2 : hDbl.eigenvalues₀ k2 = pairVal (i2, i1) := by
    have hk2_ne_k1 : k2 ≠ k1 := by
      intro h; have hval := congrArg Fin.val h; dsimp only [k1, k2] at hval; omega
    have hp_ne : (i2, i1) ≠ (i1, i1) := by
      intro h; have := congrArg (fun p : Fin M × Fin M => p.1.val) h; dsimp [i1, i2] at this; omega
    have hpair_ge : ∀ p : Fin M × Fin M, p ≠ (i1, i1) → pairVal (i2, i1) ≤ pairVal p := by
      intro p hp
      by_cases h1 : p.1 = i1
      · have h2 : p.2 ≠ i1 := fun h2 => hp (Prod.ext h1 h2)
        have hle := hμ_sec p.2 h2; dsimp [pairVal]; rw [h1]; linarith
      · have hle1 := hμ_sec p.1 h1; have hle2 := hμ_min p.2; dsimp [pairVal]; linarith
    apply le_antisymm
    · by_contra hgt; push_neg at hgt
      have h0 := hcount_lt (hDbl.eigenvalues₀ k2)
      have hLHS : (Finset.univ.filter (fun k => hDbl.eigenvalues₀ k < hDbl.eigenvalues₀ k2)).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun k => hDbl.eigenvalues₀ k < hDbl.eigenvalues₀ k2) ⊆ {k1} := by
          intro k hk; rw [Finset.mem_filter] at hk; rw [Finset.mem_singleton]
          by_contra hk1
          have hkle : k ≤ k2 := by
            have hne : k.val ≠ Fintype.card (ι × ι) - 1 := fun h => hk1 (Fin.ext h)
            change k.val ≤ Fintype.card (ι × ι) - 2; omega
          exact not_lt.mpr (hDbl.eigenvalues₀_antitone hkle) hk.2
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hRHS : 2 ≤ (Finset.univ.filter (fun p : Fin M × Fin M => pairVal p < hDbl.eigenvalues₀ k2)).card := by
        have hsub : ({(i1, i1), (i2, i1)} : Finset (Fin M × Fin M)) ⊆
            Finset.univ.filter (fun p => pairVal p < hDbl.eigenvalues₀ k2) := by
          intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rw [Finset.mem_filter]
          rcases hp with rfl | rfl
          · exact ⟨Finset.mem_univ _, lt_of_le_of_lt (add_le_add (hH.eigenvalues₀_antitone hi2_le_i1) le_rfl) hgt⟩
          · exact ⟨Finset.mem_univ _, hgt⟩
        have hcard2 : ({(i1, i1), (i2, i1)} : Finset (Fin M × Fin M)).card = 2 :=
          Finset.card_pair (Ne.symm hp_ne)
        exact hcard2 ▸ Finset.card_le_card hsub
      omega
    · by_contra hlt; push_neg at hlt
      have h0 := hcount_lt (pairVal (i2, i1))
      have hLHS : 2 ≤ (Finset.univ.filter (fun k => hDbl.eigenvalues₀ k < pairVal (i2, i1))).card := by
        have hsub : ({k1, k2} : Finset (Fin (Fintype.card (ι × ι)))) ⊆
            Finset.univ.filter (fun k => hDbl.eigenvalues₀ k < pairVal (i2, i1)) := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rw [Finset.mem_filter]
          rcases hk with rfl | rfl
          · exact ⟨Finset.mem_univ _, lt_of_le_of_lt (hk_anti k2) hlt⟩
          · exact ⟨Finset.mem_univ _, hlt⟩
        have hcard2 : ({k1, k2} : Finset (Fin (Fintype.card (ι × ι)))).card = 2 :=
          Finset.card_pair (Ne.symm hk2_ne_k1)
        exact hcard2 ▸ Finset.card_le_card hsub
      have hRHS : (Finset.univ.filter (fun p : Fin M × Fin M => pairVal p < pairVal (i2, i1))).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun p : Fin M × Fin M => pairVal p < pairVal (i2, i1)) ⊆ {(i1, i1)} := by
          intro p hp; rw [Finset.mem_filter] at hp; rw [Finset.mem_singleton]
          by_contra hp1; exact not_lt.mpr (hpair_ge p hp1) hp.2
        exact le_trans (Finset.card_le_card hsub) (by simp)
      omega
  change hDbl.eigenvalues₀ k2 - hDbl.eigenvalues₀ k1 = hH.eigenvalues₀ i2 - hH.eigenvalues₀ i1
  rw [hval1, hval2]; dsimp [pairVal]; ring

/-! ### Part 2: `embedOnRing` algebraic properties, disjoint commutation, and circuit unitarity -/

private theorem ringSite_injective {n len : ℕ} (hn : 0 < n) (hlen : len ≤ n) (x : Fin n) :
    Function.Injective (fun j : Fin len => ringSite n hn x j.val) := by
  intro j₁ j₂ h
  have hv : (x.val + j₁.val) % n = (x.val + j₂.val) % n := congrArg Fin.val h
  have h1 : j₁.val < n := lt_of_lt_of_le j₁.isLt hlen
  have h2 : j₂.val < n := lt_of_lt_of_le j₂.isLt hlen
  have heq : j₁.val = j₂.val := by
    have hx : x.val < n := x.isLt
    by_cases c1 : x.val + j₁.val < n <;> by_cases c2 : x.val + j₂.val < n
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt c2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  exact Fin.ext heq

private theorem embedOnRing_one {d r n : ℕ} (hn : 0 < n) (x : Fin n) :
    embedOnRing hn x (1 : LocalObs d r) = 1 := by
  ext σ τ
  unfold embedOnRing
  simp only [Matrix.one_apply]
  by_cases hst : σ = τ
  · subst hst; simp
  · split_ifs with h1 h2
    · exfalso; apply hst; funext k
      by_cases hk : ∃ j : Fin r, ringSite n hn x j.val = k
      · obtain ⟨j, rfl⟩ := hk; exact congrFun h2 j
      · push Not at hk; exact h1 k hk
    · rfl
    · rfl

private theorem embedOnRing_conjTranspose {d r n : ℕ} (hn : 0 < n) (x : Fin n)
    (A : LocalObs d r) :
    (embedOnRing hn x A)ᴴ = embedOnRing hn x Aᴴ := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, embedOnRing]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun k hk => (h1 k hk).symm) h2
  · exact absurd (fun k hk => (h2 k hk).symm) h1
  · exact star_zero ℂ

private theorem embedOnRing_sum {d r n : ℕ} {α : Type*} (hn : 0 < n) (x : Fin n)
    (s : Finset α) (f : α → LocalObs d r) :
    embedOnRing hn x (∑ a ∈ s, f a) = ∑ a ∈ s, embedOnRing hn x (f a) := by
  ext σ τ
  simp only [Matrix.sum_apply, embedOnRing]
  split_ifs with h
  · rfl
  · simp

private theorem embedOnRing_mul {d r n : ℕ} (hn : 0 < n) (hr : r ≤ n) (x : Fin n)
    (A B : LocalObs d r) :
    embedOnRing hn x A * embedOnRing hn x B = embedOnRing hn x (A * B) := by
  have hinj := ringSite_injective hn hr x
  ext σ τ
  rw [Matrix.mul_apply]
  unfold embedOnRing
  by_cases h : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → σ k = τ k
  · rw [if_pos h]
    let S : Finset (Fin n → Fin d) := Finset.univ.filter
      (fun ρ => ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → σ k = ρ k)
    have hsum_filter :
        ∑ ρ : Fin n → Fin d,
          (if ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → σ k = ρ k then
            A (fun j => σ (ringSite n hn x j.val)) (fun j => ρ (ringSite n hn x j.val)) else 0) *
          (if ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → ρ k = τ k then
            B (fun j => ρ (ringSite n hn x j.val)) (fun j => τ (ringSite n hn x j.val)) else 0) =
        ∑ ρ ∈ S,
          A (fun j => σ (ringSite n hn x j.val)) (fun j => ρ (ringSite n hn x j.val)) *
          B (fun j => ρ (ringSite n hn x j.val)) (fun j => τ (ringSite n hn x j.val)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      by_cases hρ : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → σ k = ρ k
      · have hρτ : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → ρ k = τ k :=
          fun k hk => (hρ k hk).symm.trans (h k hk)
        rw [if_pos hρ, if_pos hρτ, if_pos hρ]
      · rw [if_neg hρ, zero_mul, if_neg hρ]
    rw [hsum_filter]
    let lift : (Fin r → Fin d) → (Fin n → Fin d) := fun φ k =>
      if hk : ∃ j : Fin r, ringSite n hn x j.val = k then φ hk.choose else σ k
    have hlift_arc : ∀ φ (j : Fin r), lift φ (ringSite n hn x j.val) = φ j := by
      intro φ j
      have hex : ∃ j' : Fin r, ringSite n hn x j'.val = ringSite n hn x j.val := ⟨j, rfl⟩
      simp only [lift, hex, ↓reduceDIte]
      rw [hinj hex.choose_spec]
    have hlift_out : ∀ φ (k : Fin n), (∀ j : Fin r, ringSite n hn x j.val ≠ k) →
        lift φ k = σ k := by
      intro φ k hk
      have hnex : ¬ ∃ j : Fin r, ringSite n hn x j.val = k := by push_neg; exact hk
      simp [lift, hnex]
    symm
    refine Finset.sum_nbij' lift (fun ρ j => ρ (ringSite n hn x j.val))
      (fun φ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => (hlift_out φ k hk).symm⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro φ _; funext j; exact hlift_arc φ j
    · intro ρ hρ
      have hρ' := (Finset.mem_filter.mp hρ).2
      funext k
      by_cases hk : ∃ j : Fin r, ringSite n hn x j.val = k
      · obtain ⟨j, rfl⟩ := hk
        exact hlift_arc (fun j' => ρ (ringSite n hn x j'.val)) j
      · push Not at hk
        rw [hlift_out (fun j' => ρ (ringSite n hn x j'.val)) k hk, hρ' k hk]
    · intro φ _
      have harc : (fun j : Fin r => lift φ (ringSite n hn x j.val)) = φ := funext (hlift_arc φ)
      rw [harc]
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun ρ _ => ?_)
    split_ifs with h1 h2
    · exact absurd (fun k hk => (h1 k hk).trans (h2 k hk)) h
    · simp
    · simp
    · simp

private theorem embedOnRing_comm_of_disjoint {d r₁ r₂ n : ℕ} (hn : 0 < n)
    (x₁ x₂ : Fin n) (A : LocalObs d r₁) (B : LocalObs d r₂)
    (hdisj : ∀ (i : Fin r₁) (j : Fin r₂), ringSite n hn x₁ i.val ≠ ringSite n hn x₂ j.val) :
    embedOnRing hn x₁ A * embedOnRing hn x₂ B =
      embedOnRing hn x₂ B * embedOnRing hn x₁ A := by
  have heval : ∀ {ra rb : ℕ} (xa xb : Fin n) (M : LocalObs d ra) (N : LocalObs d rb)
      (_hD : ∀ (i : Fin ra) (j : Fin rb), ringSite n hn xa i.val ≠ ringSite n hn xb j.val)
      (σ τ : Fin n → Fin d),
      (embedOnRing hn xa M * embedOnRing hn xb N) σ τ =
        if ∀ k : Fin n, (∀ i : Fin ra, ringSite n hn xa i.val ≠ k) →
            (∀ j : Fin rb, ringSite n hn xb j.val ≠ k) → σ k = τ k then
          M (fun i => σ (ringSite n hn xa i.val)) (fun i => τ (ringSite n hn xa i.val)) *
          N (fun j => σ (ringSite n hn xb j.val)) (fun j => τ (ringSite n hn xb j.val))
        else 0 := by
    intro ra rb xa xb M N hD σ τ
    rw [Matrix.mul_apply]
    unfold embedOnRing
    split_ifs with hagree
    · let ρ₀ : Fin n → Fin d := fun k =>
        if ∃ i : Fin ra, ringSite n hn xa i.val = k then τ k else σ k
      rw [Finset.sum_eq_single ρ₀]
      · have h1 : ∀ k : Fin n, (∀ i : Fin ra, ringSite n hn xa i.val ≠ k) → σ k = ρ₀ k := by
          intro k hk; have hnex : ¬ ∃ i : Fin ra, ringSite n hn xa i.val = k := by push Not; exact hk
          simp [ρ₀, hnex]
        have h2 : ∀ k : Fin n, (∀ j : Fin rb, ringSite n hn xb j.val ≠ k) → ρ₀ k = τ k := by
          intro k hk
          by_cases ha : ∃ i : Fin ra, ringSite n hn xa i.val = k
          · simp [ρ₀, ha]
          · push Not at ha; simp [ρ₀, ha, hagree k ha hk]
        rw [if_pos h1, if_pos h2]
        have hAarg : (fun i : Fin ra => ρ₀ (ringSite n hn xa i.val)) =
            (fun i : Fin ra => τ (ringSite n hn xa i.val)) := by
          funext i; simp [ρ₀]
        have hBarg : (fun j : Fin rb => ρ₀ (ringSite n hn xb j.val)) =
            (fun j : Fin rb => σ (ringSite n hn xb j.val)) := by
          funext j
          have hnex : ¬ ∃ i : Fin ra, ringSite n hn xa i.val = ringSite n hn xb j.val := by
            push Not; intro i; exact hD i j
          simp [ρ₀, hnex]
        rw [hAarg, hBarg]
      · intro ρ _ hne
        split_ifs with h1 h2
        · exfalso; apply hne; ext k
          by_cases ha : ∃ i : Fin ra, ringSite n hn xa i.val = k
          · obtain ⟨i, rfl⟩ := ha
            have hnb : ∀ j : Fin rb, ringSite n hn xb j.val ≠ ringSite n hn xa i.val :=
              fun j => (hD i j).symm
            rw [h2 _ hnb]; simp [ρ₀]
          · push_neg at ha; rw [← h1 k ha]
            have hnex : ¬ ∃ i : Fin ra, ringSite n hn xa i.val = k := by push_neg; exact ha
            simp [ρ₀, hnex]
        · simp
        · simp
        · simp
      · intro h; exact absurd (Finset.mem_univ ρ₀) h
    · refine Finset.sum_eq_zero (fun ρ _ => ?_)
      split_ifs with h1 h2
      · exfalso; exact hagree (fun k hka hkb => (h1 k hka).trans (h2 k hkb))
      · simp
      · simp
      · simp
  ext σ τ
  rw [heval x₁ x₂ A B hdisj σ τ, heval x₂ x₁ B A (fun j i => (hdisj i j).symm) σ τ]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (fun k hb ha => h1 k ha hb) h2
  · exact absurd (fun k ha hb => h2 k hb ha) h1
  · rfl

private theorem embedOnRing_subinterval {d len W n : ℕ} (hn : 0 < n)
    (hW : W ≤ n) (base offset : ℕ) (hoff : offset + len ≤ W) (A : LocalObs d len) :
    embedOnRing hn ⟨base % n, Nat.mod_lt _ hn⟩ (embedSubinterval offset hoff A) =
      embedOnRing hn ⟨(base + offset) % n, Nat.mod_lt _ hn⟩ A := by
  have hsite : ∀ j : Fin len,
      ringSite n hn ⟨base % n, Nat.mod_lt _ hn⟩ (offset + j.val) =
      ringSite n hn ⟨(base + offset) % n, Nat.mod_lt _ hn⟩ j.val := by
    intro j
    apply Fin.ext
    simp only [ringSite, Nat.mod_add_mod, Nat.add_assoc]
  have hinjW := ringSite_injective hn hW ⟨base % n, Nat.mod_lt _ hn⟩
  ext σ τ
  unfold embedOnRing embedSubinterval
  by_cases hA : ∀ k : Fin n,
      (∀ j : Fin len, ringSite n hn ⟨(base + offset) % n, Nat.mod_lt _ hn⟩ j.val ≠ k) →
      σ k = τ k
  · rw [if_pos hA]
    have h1 : ∀ k : Fin n,
        (∀ j : Fin W, ringSite n hn ⟨base % n, Nat.mod_lt _ hn⟩ j.val ≠ k) → σ k = τ k := by
      intro k hk
      apply hA k
      intro j hjk
      have hjW : offset + j.val < W := lt_of_lt_of_le (Nat.add_lt_add_left j.isLt offset) hoff
      exact hk ⟨offset + j.val, hjW⟩ (by simpa [hsite j] using hjk)
    have h2 : ∀ k : Fin W, (k.val < offset ∨ offset + len ≤ k.val) →
        σ (ringSite n hn ⟨base % n, Nat.mod_lt _ hn⟩ k.val) =
        τ (ringSite n hn ⟨base % n, Nat.mod_lt _ hn⟩ k.val) := by
      intro k hk
      apply hA
      intro j hj
      have hjW : offset + j.val < W := lt_of_lt_of_le (Nat.add_lt_add_left j.isLt offset) hoff
      have heq := hinjW (by simpa [hsite j] using hj :
        ringSite n hn ⟨base % n, Nat.mod_lt _ hn⟩ (⟨offset + j.val, hjW⟩ : Fin W).val =
        ringSite n hn ⟨base % n, Nat.mod_lt _ hn⟩ k.val)
      have hv := congrArg Fin.val heq
      dsimp at hv; omega
    rw [if_pos h1, if_pos h2]
    congr 1 <;> (funext j; dsimp only; rw [hsite j])
  · rw [if_neg hA]
    split_ifs with h1 h2
    · exfalso; apply hA; intro k hk
      by_cases hmem : ∃ m : Fin W, ringSite n hn ⟨base % n, Nat.mod_lt _ hn⟩ m.val = k
      · obtain ⟨m, rfl⟩ := hmem
        have hm : m.val < offset ∨ offset + len ≤ m.val := by
          by_contra hnot; push_neg at hnot
          exact hk ⟨m.val - offset, by omega⟩ (by
            have hsub : offset + (m.val - offset) = m.val := by omega
            have hs := hsite ⟨m.val - offset, by omega⟩
            simpa [hsub] using hs.symm)
        exact h2 m hm
      · push_neg at hmem; exact h1 k hmem
    · rfl
    · rfl

/-! ### Part 3: Unitarity, commuting list products, and causal-cone locality of `PeriodicCircuit` -/

private theorem list_prod_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℂ))
    (hU : ∀ M ∈ L, M * Mᴴ = 1 ∧ Mᴴ * M = 1) :
    L.prod * L.prodᴴ = 1 ∧ L.prodᴴ * L.prod = 1 := by
  induction L with
  | nil => simp
  | cons A tl ih =>
    obtain ⟨hA1, hA2⟩ := hU A (List.mem_cons_self ..)
    obtain ⟨hT1, hT2⟩ := ih (fun M hM => hU M (List.mem_cons_of_mem A hM))
    simp only [List.prod_cons, Matrix.conjTranspose_mul]
    constructor
    · calc
        A * tl.prod * (tl.prodᴴ * Aᴴ) = A * (tl.prod * tl.prodᴴ) * Aᴴ := by simp [Matrix.mul_assoc]
        _ = A * 1 * Aᴴ := by rw [hT1]
        _ = 1 := by rw [Matrix.mul_one, hA1]
    · calc
        tl.prodᴴ * Aᴴ * (A * tl.prod) = tl.prodᴴ * (Aᴴ * A) * tl.prod := by simp [Matrix.mul_assoc]
        _ = tl.prodᴴ * 1 * tl.prod := by rw [hA2]
        _ = 1 := by rw [Matrix.mul_one, hT2]

private theorem list_prod_comm_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (L : List (Matrix ι ι ℂ))
    (hcomm : ∀ M ∈ L, A * M = M * A) :
    A * L.prod = L.prod * A := by
  induction L with
  | nil => simp
  | cons B tl ih =>
    rw [List.prod_cons, ← Matrix.mul_assoc, hcomm B (List.mem_cons_self ..),
      Matrix.mul_assoc, ih (fun M hM => hcomm M (List.mem_cons_of_mem B hM)), ← Matrix.mul_assoc]

private theorem list_prod_partition_comm {α : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : α → Matrix ι ι ℂ) (p : α → Bool) (L : List α)
    (hpair : L.Pairwise (fun a b => f a * f b = f b * f a)) :
    (L.map f).prod = ((L.filter p).map f).prod * ((L.filter (fun a => !p a)).map f).prod := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.pairwise_cons] at hpair
    have htl := ih hpair.2
    cases hpa : p a
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, hpa, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false]
      rw [htl, ← Matrix.mul_assoc,
        list_prod_comm_left (f a) ((tl.filter p).map f) (fun M hM => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hM
          exact hpair.1 b (List.mem_filter.mp hb).1),
        Matrix.mul_assoc]
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, hpa, ↓reduceIte,
        Bool.not_true, Bool.false_eq_true]
      rw [htl, Matrix.mul_assoc]

private theorem list_prod_perm_comm {α : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : α → Matrix ι ι ℂ) {L₁ L₂ : List α} (hperm : L₁.Perm L₂)
    (hcomm : ∀ a ∈ L₁, ∀ b ∈ L₁, f a * f b = f b * f a) :
    (L₁.map f).prod = (L₂.map f).prod := by
  induction hperm with
  | nil => simp
  | cons a hp ih =>
    simp only [List.map_cons, List.prod_cons]
    congr 1
    exact ih (fun x hx y hy => hcomm x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
  | swap x y l =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
    congr 1
    exact hcomm y (List.mem_cons_self ..) x (List.mem_cons_of_mem y (List.mem_cons_self ..))
  | trans hp1 hp2 ih1 ih2 =>
    have hcomm2 : ∀ a ∈ _, ∀ b ∈ _, f a * f b = f b * f a := fun a ha b hb =>
      hcomm a (hp1.symm.subset ha) b (hp1.symm.subset hb)
    exact (ih1 hcomm).trans (ih2 hcomm2)

private theorem foldl_mul_eq_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (init : Matrix ι ι ℂ) (L : List (Matrix ι ι ℂ)) :
    L.foldl (· * ·) init = init * L.prod := by
  induction L generalizing init with
  | nil => simp
  | cons A tl ih =>
    simp only [List.foldl_cons, List.prod_cons, ih, Matrix.mul_assoc]

private theorem layerUnitaryOnRing_eq_flatMap_prod {dDbl period n : ℕ} (hn : 0 < n)
    (hP : 1 ≤ period) (layer : PeriodicGateLayer dDbl period) :
    layerUnitaryOnRing hn hP layer =
      ((layer.gates.flatMap (fun g => (List.range (n / period)).map (fun q => (g, q)))).map
        (fun gq => embedOnRing hn ⟨(gq.2 * period + gq.1.start) % n, Nat.mod_lt _ hn⟩ gq.1.U)).prod := by
  unfold layerUnitaryOnRing
  have hgen : ∀ (gates : List (AlgebraicPeriodicGate dDbl period)) (init : LocalObs dDbl n),
      gates.foldl (fun acc g =>
        (List.range (n / period)).foldl (fun acc' q =>
          acc' * embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ g.U) acc) init =
      init * ((gates.flatMap (fun g => (List.range (n / period)).map (fun q => (g, q)))).map
        (fun gq => embedOnRing hn ⟨(gq.2 * period + gq.1.start) % n, Nat.mod_lt _ hn⟩ gq.1.U)).prod := by
    intro gates
    induction gates with
    | nil => intro init; simp
    | cons g tl ih =>
      intro init
      simp only [List.foldl_cons, List.flatMap_cons, List.map_append, List.prod_append]
      rw [ih]
      have hinner :
          (List.range (n / period)).foldl (fun acc' q =>
            acc' * embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ g.U) init =
          init * ((List.range (n / period)).map (fun q =>
            embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ g.U)).prod := by
        rw [← foldl_mul_eq_mul_prod, List.foldl_map]
      rw [hinner, Matrix.mul_assoc]
      congr 2
      simp [List.map_map, Function.comp_def]
  simpa using hgen layer.gates 1

private theorem layer_gates_disjoint_on_ring {dDbl period n : ℕ} (hn : 0 < n)
    (hP : 1 ≤ period) (hdvd : period ∣ n) (layer : PeriodicGateLayer dDbl period) :
    (layer.gates.flatMap (fun g => (List.range (n / period)).map (fun q => (g, q)))).Pairwise
      (fun gq₁ gq₂ =>
        ∀ (i : Fin gq₁.1.len) (j : Fin gq₂.1.len),
          ringSite n hn ⟨(gq₁.2 * period + gq₁.1.start) % n, Nat.mod_lt _ hn⟩ i.val ≠
          ringSite n hn ⟨(gq₂.2 * period + gq₂.1.start) % n, Nat.mod_lt _ hn⟩ j.val) := by
  have hPn : n / period * period = n := Nat.div_mul_cancel hdvd
  have hmodP : ∀ a : ℕ, (a % n) % period = a % period := fun a => Nat.mod_mod_of_dvd a hdvd
  have hsame : ∀ (g : AlgebraicPeriodicGate dDbl period),
      ((List.range (n / period)).map (fun q => (g, q))).Pairwise
        (fun gq₁ gq₂ =>
          ∀ (i : Fin gq₁.1.len) (j : Fin gq₂.1.len),
            ringSite n hn ⟨(gq₁.2 * period + gq₁.1.start) % n, Nat.mod_lt _ hn⟩ i.val ≠
            ringSite n hn ⟨(gq₂.2 * period + gq₂.1.start) % n, Nat.mod_lt _ hn⟩ j.val) := by
    intro g
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro q₁ q₂ hq₁ hq₂ hlt i j heq
    rw [List.mem_range] at hq₁ hq₂
    have hv : (q₁ * period + g.start + i.val) % n = (q₂ * period + g.start + j.val) % n := by
      have h0 := congrArg Fin.val heq
      simpa [ringSite, Nat.mod_add_mod, Nat.add_assoc] using h0
    have hmp : (g.start + i.val) % period = (g.start + j.val) % period := by
      have h1 := congrArg (· % period) hv
      rw [hmodP, hmodP] at h1
      simpa [Nat.add_assoc, Nat.mul_comm q₁ period, Nat.mul_comm q₂ period] using h1
    have hij : i.val = j.val := by
      have hi : i.val < period := lt_of_lt_of_le i.isLt g.hLenLe
      have hj : j.val < period := lt_of_lt_of_le j.isLt g.hLenLe
      have hs : g.start < period := g.hStart
      by_cases c1 : g.start + i.val < period <;> by_cases c2 : g.start + j.val < period
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmp; omega
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hmp; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt c2] at hmp; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmp; omega
    rw [hij] at hv
    -- Since `q₁ < q₂ < n / period`, `0 < (q₂ - q₁) * period < n`, contradicting congruence mod `n`.
    have hdiff_lt : (q₂ - q₁) * period < n := by
      calc (q₂ - q₁) * period < (n / period) * period := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        _ = n := hPn
    have hq1_le : q₁ * period ≤ q₂ * period := Nat.mul_le_mul_right period (le_of_lt hlt)
    have hsub_eq : q₂ * period + g.start + j.val =
        (q₁ * period + g.start + j.val) + (q₂ - q₁) * period := by
      have hmul : (q₂ - q₁) * period = q₂ * period - q₁ * period := Nat.sub_mul q₂ q₁ period
      omega
    rw [hsub_eq] at hv
    have h0 : ((q₂ - q₁) * period) % n = 0 := by
      have hmod1 : ∀ a b : ℕ, (a + b) % n = a % n → b % n = 0 := by
        intro a b hab
        have h1 : (a % n + b % n) % n = a % n := by rw [Nat.add_mod_mod, Nat.mod_add_mod]; exact hab
        have ha : a % n < n := Nat.mod_lt a hn
        have hb : b % n < n := Nat.mod_lt b hn
        by_cases hc : a % n + b % n < n
        · rw [Nat.mod_eq_of_lt hc] at h1; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      exact hmod1 _ _ hv.symm
    rw [Nat.mod_eq_of_lt hdiff_lt] at h0
    have hpos : 0 < (q₂ - q₁) * period := Nat.mul_pos (by omega) (by omega)
    omega
  rw [List.pairwise_flatMap]
  refine ⟨fun g _ => hsame g, ?_⟩
  refine List.Pairwise.imp ?_ layer.hDisjoint
  intro g₁ g₂ hdisj gq₁ h1 gq₂ h2 i j heq
  obtain ⟨q₁, _, rfl⟩ := List.mem_map.mp h1
  obtain ⟨q₂, _, rfl⟩ := List.mem_map.mp h2
  have hv : (q₁ * period + g₁.start + i.val) % n = (q₂ * period + g₂.start + j.val) % n := by
    have h0 := congrArg Fin.val heq
    simpa [ringSite, Nat.mod_add_mod, Nat.add_assoc] using h0
  have hmp : (g₁.start + i.val) % period = (g₂.start + j.val) % period := by
    have h1 := congrArg (· % period) hv
    rw [hmodP, hmodP] at h1
    simpa [Nat.add_assoc, Nat.mul_comm q₁ period, Nat.mul_comm q₂ period] using h1
  exact hdisj i j hmp

private theorem layerUnitaryOnRing_unitary {dDbl period n : ℕ} (hn : 0 < n)
    (hP : 1 ≤ period) (hdvd : period ∣ n) (layer : PeriodicGateLayer dDbl period) :
    layerUnitaryOnRing hn hP layer * (layerUnitaryOnRing hn hP layer)ᴴ = 1 ∧
    (layerUnitaryOnRing hn hP layer)ᴴ * layerUnitaryOnRing hn hP layer = 1 := by
  rw [layerUnitaryOnRing_eq_flatMap_prod]
  refine list_prod_unitary _ (fun M hM => ?_)
  obtain ⟨⟨g, q⟩, _, rfl⟩ := List.mem_map.mp hM
  have hglen : g.len ≤ n := le_trans g.hLenLe (Nat.le_of_dvd hn hdvd)
  rw [embedOnRing_conjTranspose, embedOnRing_mul hn hglen, embedOnRing_mul hn hglen,
    g.hU_mul_conj, g.hU_conj_mul, embedOnRing_one]
  exact ⟨rfl, rfl⟩

private theorem circuitUnitaryOnRing_unitary {spec : SpinChainSpec} (circ : PeriodicCircuit spec)
    (n : ℕ) (hn : 0 < n) (hdvd : circ.period ∣ n) :
    circuitUnitaryOnRing circ n hn * (circuitUnitaryOnRing circ n hn)ᴴ = 1 ∧
    (circuitUnitaryOnRing circ n hn)ᴴ * circuitUnitaryOnRing circ n hn = 1 := by
  unfold circuitUnitaryOnRing
  have hgen : ∀ (ls : List (PeriodicGateLayer (spec.d * spec.d) circ.period))
      (acc : LocalObs (spec.d * spec.d) n),
      acc * accᴴ = 1 ∧ accᴴ * acc = 1 →
      let res := ls.foldl (fun a layer => layerUnitaryOnRing hn circ.hPeriod layer * a) acc
      res * resᴴ = 1 ∧ resᴴ * res = 1 := by
    intro ls
    induction ls with
    | nil => intro acc hacc; exact hacc
    | cons layer tl ih =>
      intro acc ⟨h1, h2⟩
      simp only [List.foldl_cons]
      apply ih
      obtain ⟨hL1, hL2⟩ := layerUnitaryOnRing_unitary hn circ.hPeriod hdvd layer
      constructor
      · rw [Matrix.conjTranspose_mul]
        calc
          layerUnitaryOnRing hn circ.hPeriod layer * acc *
              (accᴴ * (layerUnitaryOnRing hn circ.hPeriod layer)ᴴ)
              = layerUnitaryOnRing hn circ.hPeriod layer * (acc * accᴴ) *
                (layerUnitaryOnRing hn circ.hPeriod layer)ᴴ := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [h1, Matrix.mul_one, hL1]
      · rw [Matrix.conjTranspose_mul]
        calc
          accᴴ * (layerUnitaryOnRing hn circ.hPeriod layer)ᴴ *
              (layerUnitaryOnRing hn circ.hPeriod layer * acc)
              = accᴴ * ((layerUnitaryOnRing hn circ.hPeriod layer)ᴴ *
                layerUnitaryOnRing hn circ.hPeriod layer) * acc := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hL2, Matrix.mul_one, h2]
  exact hgen circ.layers 1 ⟨by simp, by simp⟩

/-- Gate length is bounded by `layer.maxGateLen`. -/
private theorem gate_len_le_maxGateLen {dDbl period : ℕ}
    (layer : PeriodicGateLayer dDbl period) {g : AlgebraicPeriodicGate dDbl period}
    (hg : g ∈ layer.gates) : g.len ≤ layer.maxGateLen := by
  unfold PeriodicGateLayer.maxGateLen
  have hfold : ∀ (l : List ℕ) (init a : ℕ), (a ≤ init ∨ a ∈ l) → a ≤ l.foldl max init := by
    intro l
    induction l with
    | nil =>
      intro init a h; rcases h with h | h
      · exact h
      · cases h
    | cons x tl ih =>
      intro init a h
      simp only [List.foldl_cons]
      apply ih
      rcases h with h | h
      · exact Or.inl (le_trans h (le_max_left _ _))
      · rcases List.mem_cons.mp h with rfl | htl
        · exact Or.inl (le_max_right _ _)
        · exact Or.inr htl
  exact hfold _ 0 g.len (Or.inr (List.mem_map.mpr ⟨g, hg, rfl⟩))

/-- Ring-size-independent local layer unitary acting inside `[0, 2 * b)` by multiplying all
periodic gate translates completely contained in `[0, 2 * b)`. -/
private def localLayerUnitary {dDbl period : ℕ} (b : ℕ)
    (layer : PeriodicGateLayer dDbl period) : LocalObs dDbl (2 * b) :=
  let gqs := (layer.gates.flatMap (fun g =>
    (List.range (2 * b / period)).map (fun q => (g, q)))).filter
      (fun gq => decide (gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b))
  (gqs.map (fun gq =>
    if h : gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b then
      embedSubinterval (gq.2 * period + gq.1.start) h gq.1.U
    else 1)).prod

/-- Ring-size-independent local circuit conjugation on `[0, 2 * b)`. -/
private def localCircConj {spec : SpinChainSpec} (circ : PeriodicCircuit spec)
    (ls : List (PeriodicGateLayer (spec.d * spec.d) circ.period))
    (op0 : LocalObs (spec.d * spec.d) (2 * circ.b)) :
    LocalObs (spec.d * spec.d) (2 * circ.b) :=
  ls.foldl (fun op layer =>
    let Uloc := localLayerUnitary circ.b layer
    Uloc * op * Ulocᴴ) op0

/-- Predicate that a local operator on `Fin W` is supported inside the subinterval `[lo, hi)`. -/
private def SupportedInInterval {d W : ℕ} (lo hi : ℕ) (op : LocalObs d W) : Prop :=
  ∃ (hlen : hi - lo ≤ W) (hle : lo + (hi - lo) ≤ W) (core : LocalObs d (hi - lo)),
    op = embedSubinterval lo hle core

/-- Exact causal-cone theorem for a single periodic layer: conjugating an operator supported in
`[lo, hi)` (inside `[0, 2b)` with margin `m = layer.maxGateLen ≤ lo` and `hi + m ≤ 2b`) on
any ring of size `n` (`3 * b ≤ n`, `b ∣ n`) at block offset `y * b` agrees identically with
embedding `localLayerUnitary b layer * op * (localLayerUnitary b layer)ᴴ` at `y * b`. -/
private theorem layer_causal_cone_eq {dDbl period b n : ℕ}
    (hn : 0 < n) (hP : 1 ≤ period) (hb_pos : 1 ≤ b)
    (hpb : period ∣ b) (hbn : b ∣ n) (h3b : 3 * b ≤ n)
    (layer : PeriodicGateLayer dDbl period)
    (y lo hi : ℕ) (hlo_le_hi : lo ≤ hi)
    (hlo_margin : layer.maxGateLen ≤ lo) (hhi_margin : hi + layer.maxGateLen ≤ 2 * b)
    (op : LocalObs dDbl (2 * b)) (hsupp : SupportedInInterval lo hi op) :
    let Uring := layerUnitaryOnRing hn hP layer
    let Uloc := localLayerUnitary b layer
    Uring * embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ op * Uringᴴ =
      embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (Uloc * op * Ulocᴴ) ∧
    SupportedInInterval (lo - layer.maxGateLen) (hi + layer.maxGateLen) (Uloc * op * Ulocᴴ) := by
  intro Uring Uloc
  have h2b_le_n : 2 * b ≤ n := by omega
  have hpn : period ∣ n := dvd_trans hpb hbn
  have hkb_eq : b / period * period = b := Nat.div_mul_cancel hpb
  have hkn_eq : n / period * period = n := Nat.div_mul_cancel hpn
  have h2kb_eq : 2 * b / period = 2 * (b / period) := by
    rw [Nat.mul_div_assoc 2 hpb]
  let kb := b / period
  let kn := n / period
  have hkn_pos : 0 < kn := Nat.div_pos (Nat.le_of_dvd hn hpn) (by omega)
  have h2kb_le_kn : 2 * kb ≤ kn := by
    have h1 : 2 * b ≤ n := h2b_le_n
    have h2 : (2 * kb) * period ≤ kn * period := by
      calc (2 * kb) * period = 2 * (kb * period) := by ring
        _ = 2 * b := by rw [hkb_eq]
        _ ≤ n := h1
        _ = kn * period := hkn_eq.symm
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  -- Express `Uring` as product of all `(g, q)` gates on the `n`-site ring.
  let allGates := layer.gates.flatMap (fun g => (List.range kn).map (fun q => (g, q)))
  let ringGateMat : AlgebraicPeriodicGate dDbl period × ℕ → LocalObs dDbl n := fun gq =>
    embedOnRing hn ⟨(gq.2 * period + gq.1.start) % n, Nat.mod_lt _ hn⟩ gq.1.U
  have hUring_prod : Uring = (allGates.map ringGateMat).prod :=
    layerUnitaryOnRing_eq_flatMap_prod hn hP layer
  have hall_disj := layer_gates_disjoint_on_ring hn hP hpn layer
  have hall_comm : allGates.Pairwise (fun a b => ringGateMat a * ringGateMat b = ringGateMat b * ringGateMat a) :=
    List.Pairwise.imp (fun h => embedOnRing_comm_of_disjoint hn _ _ _ _ h) hall_disj
  -- For any `q < kn`, its relative block-period offset from `y * kb` modulo `kn`:
  let relQ : ℕ → ℕ := fun q => (q + kn - (y * kb) % kn) % kn
  -- Predicate `inWin`: the gate `(g, q)` fits completely inside `[y*b, y*b + 2*b)`.
  let inWin : AlgebraicPeriodicGate dDbl period × ℕ → Bool := fun gq =>
    decide (relQ gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b)
  -- Partition `Uring = Uin * Uout`:
  have hpart : Uring = ((allGates.filter inWin).map ringGateMat).prod *
      ((allGates.filter (fun gq => !inWin gq)).map ringGateMat).prod := by
    rw [hUring_prod]
    exact list_prod_partition_comm ringGateMat inWin allGates hall_comm
  -- Key relation: for any `q < kn`, `(q * period) % n = ((y * b + relQ q * period) % n)`.
  have hrelQ_mul : ∀ (g_start q : ℕ), q < kn →
      (q * period + g_start) % n = (y * b + (relQ q * period + g_start)) % n := by
    intro g_start q hq
    -- Prove `(y * kb + relQ q) % kn = q`:
    have hq_eq : (y * kb + relQ q) % kn = q := by
      have hmod : (y * kb) % kn < kn := Nat.mod_lt _ hkn_pos
      dsimp only [relQ]
      have h1 : ((y * kb) % kn + (q + kn - (y * kb) % kn) % kn) % kn = q % kn := by
        rw [Nat.add_mod_mod]
        have hsum : (y * kb) % kn + (q + kn - (y * kb) % kn) = q + kn := by omega
        rw [hsum, Nat.add_mod_right]
      rw [← Nat.mod_add_mod, h1, Nat.mod_eq_of_lt hq]
    have hmulP : ((y * kb + relQ q) * period) % n = (q * period) % n := by
      calc ((y * kb + relQ q) * period) % n
          = ((y * kb + relQ q) * period) % (kn * period) := by rw [hkn_eq]
        _ = ((y * kb + relQ q) % kn) * period := Nat.mul_mod_mul_right period _ kn
        _ = q * period := by rw [hq_eq]
        _ = (q * period) % (kn * period) :=
            (Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hq (by omega))).symm
        _ = (q * period) % n := by rw [hkn_eq]
    have hyb : y * b = y * kb * period := by rw [Nat.mul_assoc, hkb_eq]
    have hadd : y * b + (relQ q * period + g_start) = (y * kb + relQ q) * period + g_start := by
      rw [hyb]; ring
    rw [hadd]
    calc (q * period + g_start) % n
        = ((q * period) % n + g_start) % n := (Nat.mod_add_mod ..).symm
      _ = (((y * kb + relQ q) * period) % n + g_start) % n := by rw [hmulP]
      _ = ((y * kb + relQ q) * period + g_start) % n := Nat.mod_add_mod ..
  -- Step 1: Every gate in `allGates.filter (!inWin ·)` is disjoint from `[y*b + lo, y*b + hi)`.
  obtain ⟨hlen_op, hle_op, core, rfl⟩ := hsupp
  have hop_eq : embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (embedSubinterval lo hle_op core) =
      embedOnRing hn ⟨(y * b + lo) % n, Nat.mod_lt _ hn⟩ core :=
    embedOnRing_subinterval hn h2b_le_n (y * b) lo hle_op core
  have hout_comm :
      ((allGates.filter (fun gq => !inWin gq)).map ringGateMat).prod *
        embedOnRing hn ⟨(y * b + lo) % n, Nat.mod_lt _ hn⟩ core =
      embedOnRing hn ⟨(y * b + lo) % n, Nat.mod_lt _ hn⟩ core *
      ((allGates.filter (fun gq => !inWin gq)).map ringGateMat).prod := by
    symm
    refine list_prod_comm_left _ _ (fun M hM => ?_)
    obtain ⟨⟨g, q⟩, hgq, rfl⟩ := List.mem_map.mp hM
    rw [List.mem_filter] at hgq
    obtain ⟨hgq_mem, hnot_in⟩ := hgq
    obtain ⟨g', hg', hq_mem⟩ := List.mem_flatMap.mp hgq_mem
    obtain ⟨q', hq', heq_gq⟩ := List.mem_map.mp hq_mem
    cases heq_gq
    rw [List.mem_range] at hq'
    have hnot : ¬ (relQ q * period + g.start + g.len ≤ 2 * b) := by
      simpa [inWin] using hnot_in
    refine embedOnRing_comm_of_disjoint hn _ _ _ _ (fun i j heq => ?_)
    -- `i : Fin (hi - lo)`, `j : Fin g.len`, and `(y*b + lo + i) % n = (q*period + g.start + j) % n`.
    have hv : (y * b + (lo + i.val)) % n = (y * b + (relQ q * period + g.start + j.val)) % n := by
      have h0 := congrArg Fin.val heq
      simp only [ringSite, Nat.mod_add_mod, Nat.add_assoc] at h0
      have hshift := hrelQ_mul (g.start + j.val) q hq'
      rw [h0, hshift]
      simp [Nat.add_assoc]
    -- Cancel `y * b` modulo `n`:
    have hv' : (lo + i.val) % n = (relQ q * period + g.start + j.val) % n :=
      nat_mod_add_cancel hn hv
    have hglen : g.len ≤ layer.maxGateLen := gate_len_le_maxGateLen layer hg'
    have hi_lt : i.val < hi - lo := i.isLt
    have hj_lt : j.val < g.len := j.isLt
    have hlo_i_lt : lo + i.val < n := by omega
    rw [Nat.mod_eq_of_lt hlo_i_lt] at hv'
    -- Notice `relQ q * period + g.start < kn * period = n` and `j.val < g.len ≤ layer.maxGateLen ≤ lo`.
    have hrel_lt : relQ q < kn := Nat.mod_lt _ hkn_pos
    have hpos_lt_n : relQ q * period + g.start < n := by
      have h1 : (relQ q + 1) * period ≤ kn * period :=
        Nat.mul_le_mul_right period hrel_lt
      have h2 : g.start < period := g.hStart
      rw [hkn_eq] at h1
      nlinarith
    by_cases hwrap : relQ q * period + g.start + j.val < n
    · rw [Nat.mod_eq_of_lt hwrap] at hv'
      omega
    · have hsub_lt : relQ q * period + g.start + j.val - n < n := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt] at hv'
      omega
  -- Cancel `Uout` from `Uring * A * Uringᴴ`:
  have hout_unit :
      ((allGates.filter (fun gq => !inWin gq)).map ringGateMat).prod *
      ((allGates.filter (fun gq => !inWin gq)).map ringGateMat).prodᴴ = 1 := by
    refine (list_prod_unitary _ (fun M hM => ?_)).1
    obtain ⟨⟨g, q⟩, _, rfl⟩ := List.mem_map.mp hM
    have hglen : g.len ≤ n := le_trans g.hLenLe (Nat.le_of_dvd hn hpn)
    rw [embedOnRing_conjTranspose, embedOnRing_mul hn hglen, embedOnRing_mul hn hglen,
      g.hU_mul_conj, g.hU_conj_mul, embedOnRing_one]
    exact ⟨rfl, rfl⟩
  have hcancel_out :
      Uring * embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (embedSubinterval lo hle_op core) * Uringᴴ =
      ((allGates.filter inWin).map ringGateMat).prod *
        embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (embedSubinterval lo hle_op core) *
      ((allGates.filter inWin).map ringGateMat).prodᴴ := by
    rw [hop_eq, hpart, Matrix.conjTranspose_mul]
    calc
      ((allGates.filter inWin).map ringGateMat).prod *
        ((allGates.filter (fun gq => !inWin gq)).map ringGateMat).prod *
        embedOnRing hn ⟨(y * b + lo) % n, Nat.mod_lt _ hn⟩ core *
        (((allGates.filter (fun gq => !inWin gq)).map ringGateMat).prodᴴ *
          ((allGates.filter inWin).map ringGateMat).prodᴴ)
          = ((allGates.filter inWin).map ringGateMat).prod *
              (((allGates.filter (fun gq => !inWin gq)).map ringGateMat).prod *
                embedOnRing hn ⟨(y * b + lo) % n, Nat.mod_lt _ hn⟩ core) *
              ((allGates.filter (fun gq => !inWin gq)).map ringGateMat).prodᴴ *
              ((allGates.filter inWin).map ringGateMat).prodᴴ := by simp [Matrix.mul_assoc]
      _ = ((allGates.filter inWin).map ringGateMat).prod *
            (embedOnRing hn ⟨(y * b + lo) % n, Nat.mod_lt _ hn⟩ core *
              (((allGates.filter (fun gq => !inWin gq)).map ringGateMat).prod *
                ((allGates.filter (fun gq => !inWin gq)).map ringGateMat).prodᴴ)) *
            ((allGates.filter inWin).map ringGateMat).prodᴴ := by
          rw [hout_comm]; simp [Matrix.mul_assoc]
      _ = ((allGates.filter inWin).map ringGateMat).prod *
            embedOnRing hn ⟨(y * b + lo) % n, Nat.mod_lt _ hn⟩ core *
            ((allGates.filter inWin).map ringGateMat).prodᴴ := by
          rw [hout_unit, Matrix.mul_one]
  -- Step 2: Identify `((allGates.filter inWin).map ringGateMat).prod` with `embedOnRing (y*b) Uloc`
  have hUin_eq :
      ((allGates.filter inWin).map ringGateMat).prod =
      embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ Uloc := by
    -- Express `embedOnRing (y*b) Uloc` as a product of embedded local gates:
    let locGates := (layer.gates.flatMap (fun g =>
      (List.range (2 * b / period)).map (fun q' => (g, q')))).filter
        (fun gq => decide (gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b))
    let locGateMat : AlgebraicPeriodicGate dDbl period × ℕ → LocalObs dDbl (2 * b) := fun gq =>
      if h : gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b then
        embedSubinterval (gq.2 * period + gq.1.start) h gq.1.U
      else 1
    have hembed_prod : ∀ L : List (LocalObs dDbl (2 * b)),
        embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ L.prod =
        (L.map (embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩)).prod := by
      intro L
      induction L with
      | nil => exact embedOnRing_one hn _
      | cons M tl ih =>
        rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih, embedOnRing_mul hn h2b_le_n]
    change ((allGates.filter inWin).map ringGateMat).prod =
      embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (locGates.map locGateMat).prod
    rw [hembed_prod, List.map_map]
    -- Map `(g, q) ↦ (g, relQ q)` is a bijection from `allGates.filter inWin` to `locGates`
    have hperm : ((allGates.filter inWin).map (fun gq => (gq.1, relQ gq.2))).Perm locGates := by
      -- Both lists are `flatMap` over `layer.gates`; prove permutation gate by gate
      have hfilter_flatMap :
          ∀ (f : AlgebraicPeriodicGate dDbl period → List (AlgebraicPeriodicGate dDbl period × ℕ))
            (p : AlgebraicPeriodicGate dDbl period × ℕ → Bool)
            (l : List (AlgebraicPeriodicGate dDbl period)),
          (l.flatMap f).filter p = l.flatMap (fun a => (f a).filter p) := by
        intro f p l
        induction l with
        | nil => rfl
        | cons a tl ih => simp [List.flatMap_cons, List.filter_append, ih]
      change (((layer.gates.flatMap (fun g => (List.range kn).map (fun q => (g, q)))).filter inWin).map
          (fun gq => (gq.1, relQ gq.2))).Perm
        ((layer.gates.flatMap (fun g => (List.range (2 * b / period)).map (fun q' => (g, q')))).filter
          (fun gq => decide (gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b)))
      rw [hfilter_flatMap (fun g => (List.range kn).map (fun q => (g, q))) inWin layer.gates,
        hfilter_flatMap (fun g => (List.range (2 * b / period)).map (fun q' => (g, q')))
          (fun gq => decide (gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b)) layer.gates,
        List.map_flatMap]
      -- The permutation for each gate, by induction on `layer.gates`:
      have hgate_perm : ∀ g : AlgebraicPeriodicGate dDbl period,
          ((((List.range kn).map (fun q => (g, q))).filter inWin).map (fun gq => (gq.1, relQ gq.2))).Perm
            (((List.range (2 * b / period)).map (fun q' => (g, q'))).filter
              (fun gq => decide (gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b))) := by
        intro g
        -- Use `List.perm_ext_iff_of_nodup`
        have hnd1 : ((((List.range kn).map (fun q => (g, q))).filter inWin).map
            (fun gq => (gq.1, relQ gq.2))).Nodup := by
          rw [List.nodup_map_iff_inj_on]
          · intro a ha b' hb' heq
            rw [List.mem_filter] at ha hb'
            obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.mp ha.1
            obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.mp hb'.1
            rw [List.mem_range] at hq₁ hq₂
            have hrel_eq : relQ q₁ = relQ q₂ := congrArg Prod.snd heq
            have hq_recover : ∀ q < kn, (y * kb + relQ q) % kn = q := by
              intro q hq
              have hmod : (y * kb) % kn < kn := Nat.mod_lt _ hkn_pos
              dsimp only [relQ]
              have h1 : ((y * kb) % kn + (q + kn - (y * kb) % kn) % kn) % kn = q % kn := by
                rw [Nat.add_mod_mod]
                have hsum : (y * kb) % kn + (q + kn - (y * kb) % kn) = q + kn := by omega
                rw [hsum, Nat.add_mod_right]
              rw [← Nat.mod_add_mod, h1, Nat.mod_eq_of_lt hq]
            have hq12 : q₁ = q₂ := by rw [← hq_recover q₁ hq₁, ← hq_recover q₂ hq₂, hrel_eq]
            rw [hq12]
          · exact ((List.nodup_range.map (fun _ _ h => congrArg Prod.snd h)).filter _)
        have hnd2 : (((List.range (2 * b / period)).map (fun q' => (g, q'))).filter
            (fun gq => decide (gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b))).Nodup :=
          (List.nodup_range.map (fun _ _ h => congrArg Prod.snd h)).filter _
        rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
        intro x
        simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, inWin]
        constructor
        · rintro ⟨⟨g₁, q⟩, ⟨⟨q', hq', h1⟩, hle⟩, rfl⟩
          cases h1
          refine ⟨⟨relQ q, ?_, rfl⟩, hle⟩
          rw [h2kb_eq]
          have h1 : relQ q * period < (2 * kb) * period := by
            have h2b : (2 * kb) * period = 2 * b := by
              calc (2 * kb) * period = 2 * (kb * period) := by ring
                _ = 2 * b := by rw [hkb_eq]
            rw [h2b]
            have hgl : 0 < g.len := g.hLen
            have hlt : relQ q * period < relQ q * period + (g.start + g.len) :=
              Nat.lt_add_of_pos_right (Nat.add_pos_right g.start hgl)
            exact Nat.lt_of_lt_of_le hlt (by simpa [Nat.add_assoc] using hle)
          exact Nat.lt_of_mul_lt_mul_right h1
        · rintro ⟨⟨q', hq', rfl⟩, hle⟩
          let q := (y * kb + q') % kn
          have hq_lt : q < kn := Nat.mod_lt _ hkn_pos
          have hq'_lt_kn : q' < kn := lt_of_lt_of_le (by rwa [h2kb_eq] at hq') h2kb_le_kn
          have hrel_q : relQ q = q' := by
            dsimp only [relQ, q]
            have hmod : (y * kb) % kn < kn := Nat.mod_lt _ hkn_pos
            have h1 : ((y * kb + q') % kn + kn - (y * kb) % kn) % kn = q' % kn := by
              by_cases hc : (y * kb) % kn + q' < kn
              · have hqval : (y * kb + q') % kn = (y * kb) % kn + q' := by
                  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hc]
                rw [hqval]
                have : (y * kb) % kn + q' + kn - (y * kb) % kn = q' + kn := by omega
                rw [this, Nat.add_mod_right]
              · have hqval : (y * kb + q') % kn = (y * kb) % kn + q' - kn := by
                  rw [← Nat.mod_add_mod, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [hqval]
                have : (y * kb) % kn + q' - kn + kn - (y * kb) % kn = q' := by omega
                rw [this]
            rw [h1, Nat.mod_eq_of_lt hq'_lt_kn]
          exact ⟨(g, q), ⟨⟨q, hq_lt, rfl⟩, by rwa [hrel_q]⟩, by simp [hrel_q]⟩
      -- Lift per-gate perm through flatMap:
      clear hfilter_flatMap
      induction layer.gates with
      | nil => exact List.Perm.nil
      | cons g tl ih =>
        simp only [List.flatMap_cons]
        exact (hgate_perm g).append ih
    -- Show `ringGateMat gq = embedOnRing (y*b) (locGateMat (gq.1, relQ gq.2))` on `allGates.filter inWin`
    have hmat_eq : ∀ gq ∈ allGates.filter inWin,
        ringGateMat gq =
          embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (locGateMat (gq.1, relQ gq.2)) := by
      intro gq hgq
      rw [List.mem_filter] at hgq
      obtain ⟨hgq_mem, hwin⟩ := hgq
      obtain ⟨g', _, hq_mem⟩ := List.mem_flatMap.mp hgq_mem
      obtain ⟨q', hq', heq⟩ := List.mem_map.mp hq_mem
      cases heq
      rw [List.mem_range] at hq'
      have hle : relQ q' * period + g'.start + g'.len ≤ 2 * b := by simpa [inWin] using hwin
      simp only [locGateMat, hle, ↓reduceDIte, ringGateMat]
      rw [embedOnRing_subinterval hn h2b_le_n (y * b) (relQ q' * period + g'.start) hle g'.U]
      congr 1; apply Fin.ext; exact hrelQ_mul g'.start q' hq'
    have hmap_eq : (allGates.filter inWin).map ringGateMat =
        ((allGates.filter inWin).map (fun gq => (gq.1, relQ gq.2))).map
          (fun gq => embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (locGateMat gq)) := by
      rw [List.map_map]
      exact List.map_congr_left hmat_eq
    rw [hmap_eq]
    -- All embedded local gates pairwise commute because their images under `ringGateMat` do
    have hcomm_mapped : ∀ a ∈ (allGates.filter inWin).map (fun gq => (gq.1, relQ gq.2)),
        ∀ b' ∈ (allGates.filter inWin).map (fun gq => (gq.1, relQ gq.2)),
          embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (locGateMat a) *
            embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (locGateMat b') =
          embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (locGateMat b') *
            embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (locGateMat a) := by
      intro a ha b' hb'
      obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.mp ha
      obtain ⟨x₂, hx₂, rfl⟩ := List.mem_map.mp hb'
      rw [← hmat_eq x₁ hx₁, ← hmat_eq x₂ hx₂]
      have hpair_f := hall_comm.filter inWin
      have hsymm : ∀ (L : List (AlgebraicPeriodicGate dDbl period × ℕ)),
          L.Pairwise (fun a b => ringGateMat a * ringGateMat b = ringGateMat b * ringGateMat a) →
          ∀ u ∈ L, ∀ v ∈ L, ringGateMat u * ringGateMat v = ringGateMat v * ringGateMat u := by
        intro L hL
        induction L with
        | nil => intro u hu; cases hu
        | cons a tl ih =>
          rw [List.pairwise_cons] at hL
          intro u hu v hv
          rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
          · rfl
          · exact hL.1 v hv'
          · exact (hL.1 u hu').symm
          · exact ih hL.2 u hu' v hv'
      exact hsymm _ hpair_f x₁ hx₁ x₂ hx₂
    exact list_prod_perm_comm (fun gq => embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (locGateMat gq))
      hperm hcomm_mapped
  -- Combine Step 1 and Step 2
  have hmain_eq :
      Uring * embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (embedSubinterval lo hle_op core) * Uringᴴ =
      embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩
        (Uloc * embedSubinterval lo hle_op core * Ulocᴴ) := by
    rw [hcancel_out, hUin_eq, embedOnRing_conjTranspose,
      embedOnRing_mul hn h2b_le_n, embedOnRing_mul hn h2b_le_n]
  -- Step 3: Show `Uloc * embedSubinterval lo hle_op core * Ulocᴴ` is supported in
  -- `[lo - layer.maxGateLen, hi + layer.maxGateLen)`.
  have hsupp_out :
      SupportedInInterval (lo - layer.maxGateLen) (hi + layer.maxGateLen)
        (Uloc * embedSubinterval lo hle_op core * Ulocᴴ) := by
    -- Reuse the same partition argument inside `Fin (2 * b)`. Every local gate outside
    -- `[lo - m, hi + m)` is disjoint from `[lo, hi)` and cancels, while every gate meeting `[lo, hi)`
    -- lies inside `[lo - m, hi + m)`
    let lo' := lo - layer.maxGateLen
    let hi' := hi + layer.maxGateLen
    have hlo'_le : lo' ≤ lo := Nat.sub_le lo _
    have hhi'_le : hi' ≤ 2 * b := hhi_margin
    have hle' : lo' + (hi' - lo') ≤ 2 * b := by omega
    -- We check directly that `Uloc * op * Ulocᴴ` has the `embedSubinterval lo' hle'` form
    -- by splitting `locGates` into those inside `[lo', hi')` vs those outside `[lo', hi')`
    let locGates := (layer.gates.flatMap (fun g =>
      (List.range (2 * b / period)).map (fun q' => (g, q')))).filter
        (fun gq => decide (gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b))
    let locGateMat : AlgebraicPeriodicGate dDbl period × ℕ → LocalObs dDbl (2 * b) := fun gq =>
      if h : gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b then
        embedSubinterval (gq.2 * period + gq.1.start) h gq.1.U
      else 1
    let inSub : AlgebraicPeriodicGate dDbl period × ℕ → Bool := fun gq =>
      decide (lo' ≤ gq.2 * period + gq.1.start ∧ gq.2 * period + gq.1.start + gq.1.len ≤ hi')
    -- Note that on `Fin (2 * b)` (`2 * b > 0`), `embedSubinterval offset h A = embedOnRing h2b_pos ⟨offset, _⟩ A`
    have h2b_pos : 0 < 2 * b := by omega
    have hsub_eq_ring : ∀ {len : ℕ} (off : ℕ) (hoff : off + len ≤ 2 * b) (A : LocalObs dDbl len),
        embedSubinterval off hoff A = embedOnRing h2b_pos ⟨off % (2 * b), Nat.mod_lt _ h2b_pos⟩ A := by
      intro len off hoff A
      have h0 := embedOnRing_subinterval h2b_pos le_rfl 0 off hoff A
      have hid : ∀ M : LocalObs dDbl (2 * b), embedOnRing h2b_pos ⟨0 % (2 * b), Nat.mod_lt _ h2b_pos⟩ M = M := by
        intro M; ext σ τ; unfold embedOnRing
        have hzero : (⟨0 % (2 * b), Nat.mod_lt _ h2b_pos⟩ : Fin (2 * b)) = ⟨0, h2b_pos⟩ :=
          Fin.ext (Nat.zero_mod _)
        rw [hzero]
        have hall : ∀ k : Fin (2 * b), (∀ j : Fin (2 * b), ringSite (2 * b) h2b_pos ⟨0, h2b_pos⟩ j.val ≠ k) → σ k = τ k := by
          intro k hk; exfalso; exact hk k (by apply Fin.ext; simp [ringSite, Nat.mod_eq_of_lt k.isLt])
        rw [if_pos hall]
        have harg : ∀ f : Fin (2 * b) → Fin dDbl,
            (fun j : Fin (2 * b) => f (ringSite (2 * b) h2b_pos ⟨0, h2b_pos⟩ j.val)) = f := by
          intro f; funext j; congr 1; apply Fin.ext; simp [ringSite, Nat.mod_eq_of_lt j.isLt]
        rw [harg σ, harg τ]
      rw [hid] at h0; simpa using h0
    have hloc_pair : locGates.Pairwise (fun a b' => locGateMat a * locGateMat b' = locGateMat b' * locGateMat a) := by
      -- Pull back from `layer_gates_disjoint_on_ring` on `n = 2 * b` (since `period ∣ 2 * b`)
      have hdvd2b : period ∣ 2 * b := dvd_mul_of_dvd_right hpb 2
      have hdisj2b := (layer_gates_disjoint_on_ring h2b_pos hP hdvd2b layer).filter
        (fun gq => decide (gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b))
      refine List.Pairwise.imp_of_mem ?_ hdisj2b
      intro gq₁ gq₂ h1 h2 hdisj
      have hle1 : gq₁.2 * period + gq₁.1.start + gq₁.1.len ≤ 2 * b := by
        simpa [locGates] using (List.mem_filter.mp h1).2
      have hle2 : gq₂.2 * period + gq₂.1.start + gq₂.1.len ≤ 2 * b := by
        simpa [locGates] using (List.mem_filter.mp h2).2
      simp only [locGateMat, hle1, hle2, ↓reduceDIte, hsub_eq_ring]
      exact embedOnRing_comm_of_disjoint h2b_pos _ _ _ _ hdisj
    have hpart_loc : Uloc = ((locGates.filter inSub).map locGateMat).prod *
        ((locGates.filter (fun gq => !inSub gq)).map locGateMat).prod :=
      list_prod_partition_comm locGateMat inSub locGates hloc_pair
    -- Every gate in `locGates.filter (!inSub ·)` is disjoint from `[lo, hi)`, hence commutes with `op`
    have hloc_out_comm :
        ((locGates.filter (fun gq => !inSub gq)).map locGateMat).prod *
          embedSubinterval lo hle_op core =
        embedSubinterval lo hle_op core *
        ((locGates.filter (fun gq => !inSub gq)).map locGateMat).prod := by
      symm
      refine list_prod_comm_left _ _ (fun M hM => ?_)
      obtain ⟨⟨g, q⟩, hgq, rfl⟩ := List.mem_map.mp hM
      rw [List.mem_filter] at hgq
      have hmem_loc := hgq.1
      have hnot_sub : ¬ (lo' ≤ q * period + g.start ∧ q * period + g.start + g.len ≤ hi') := by
        intro hc
        have htr : inSub (g, q) = true := decide_eq_true hc
        have hfa : (!inSub (g, q)) = true := hgq.2
        rw [htr] at hfa; cases hfa
      have hle_g : q * period + g.start + g.len ≤ 2 * b := by
        simpa [locGates] using (List.mem_filter.mp hmem_loc).2
      have hg_in : g ∈ layer.gates := by
        obtain ⟨g', hg', hmap⟩ := List.mem_flatMap.mp (List.mem_filter.mp hmem_loc).1
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hmap
        cases heq; exact hg'
      have hglen : g.len ≤ layer.maxGateLen := gate_len_le_maxGateLen layer hg_in
      simp only [locGateMat, hle_g, ↓reduceDIte, hsub_eq_ring]
      refine embedOnRing_comm_of_disjoint h2b_pos _ _ _ _ (fun i j heq => ?_)
      have hv : (lo + i.val) % (2 * b) = (q * period + g.start + j.val) % (2 * b) := by
        have h0 := congrArg Fin.val heq
        simpa [ringSite, Nat.mod_add_mod, Nat.add_assoc] using h0
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      have hi_lt : i.val < hi - lo := i.isLt
      have hj_lt : j.val < g.len := j.isLt
      omega
    have hloc_out_unit :
        ((locGates.filter (fun gq => !inSub gq)).map locGateMat).prod *
        ((locGates.filter (fun gq => !inSub gq)).map locGateMat).prodᴴ = 1 := by
      refine (list_prod_unitary _ (fun M hM => ?_)).1
      obtain ⟨⟨g, q⟩, hgq, rfl⟩ := List.mem_map.mp hM
      have hle_g : q * period + g.start + g.len ≤ 2 * b := by
        simpa [locGates] using (List.mem_filter.mp (List.mem_filter.mp hgq).1).2
      have hglen2b : g.len ≤ 2 * b := by omega
      simp only [locGateMat, hle_g, ↓reduceDIte, hsub_eq_ring]
      rw [embedOnRing_conjTranspose, embedOnRing_mul h2b_pos hglen2b,
        embedOnRing_mul h2b_pos hglen2b, g.hU_mul_conj, g.hU_conj_mul, embedOnRing_one]
      exact ⟨rfl, rfl⟩
    -- Every gate in `locGates.filter inSub` is of the form `embedSubinterval lo' hle' _`
    have hloc_in_sub : ∃ W : LocalObs dDbl (hi' - lo'),
        ((locGates.filter inSub).map locGateMat).prod = embedSubinterval lo' hle' W := by
      have hsub_one : embedSubinterval lo' hle' (1 : LocalObs dDbl (hi' - lo')) = 1 := by
        rw [hsub_eq_ring]; exact embedOnRing_one h2b_pos _
      have hsub_mul : ∀ A B : LocalObs dDbl (hi' - lo'),
          embedSubinterval lo' hle' A * embedSubinterval lo' hle' B =
          embedSubinterval lo' hle' (A * B) := by
        intro A B; rw [hsub_eq_ring, hsub_eq_ring, hsub_eq_ring, embedOnRing_mul h2b_pos (by omega)]
      have hgen : ∀ L : List (AlgebraicPeriodicGate dDbl period × ℕ),
          (∀ gq ∈ L, gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b ∧
            lo' ≤ gq.2 * period + gq.1.start ∧ gq.2 * period + gq.1.start + gq.1.len ≤ hi') →
          ∃ W : LocalObs dDbl (hi' - lo'), (L.map locGateMat).prod = embedSubinterval lo' hle' W := by
        intro L
        induction L with
        | nil => intro _; exact ⟨1, hsub_one.symm⟩
        | cons gq tl ih =>
          intro hL
          obtain ⟨hle2b, hge, hlehi⟩ := hL gq (List.mem_cons_self ..)
          obtain ⟨Wtl, hWtl⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem gq hx))
          have hoff_sub : (gq.2 * period + gq.1.start - lo') + gq.1.len ≤ hi' - lo' := by omega
          have hfirst : locGateMat gq =
              embedSubinterval lo' hle' (embedSubinterval (gq.2 * period + gq.1.start - lo') hoff_sub gq.1.U) := by
            simp only [locGateMat, hle2b, ↓reduceDIte, hsub_eq_ring]
            rw [embedOnRing_subinterval h2b_pos (by omega) lo' (gq.2 * period + gq.1.start - lo') hoff_sub gq.1.U]
            have hsum : lo' + (gq.2 * period + gq.1.start - lo') = gq.2 * period + gq.1.start := by omega
            rw [hsum]
          refine ⟨embedSubinterval (gq.2 * period + gq.1.start - lo') hoff_sub gq.1.U * Wtl, ?_⟩
          rw [List.map_cons, List.prod_cons, hfirst, hWtl, hsub_mul]
      exact hgen (locGates.filter inSub) (fun gq hgq => by
        rw [List.mem_filter] at hgq
        have h1 : gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b := by
          simpa [locGates] using (List.mem_filter.mp hgq.1).2
        have h2 : lo' ≤ gq.2 * period + gq.1.start ∧ gq.2 * period + gq.1.start + gq.1.len ≤ hi' := by
          simpa [inSub] using hgq.2
        exact ⟨h1, h2.1, h2.2⟩)
    obtain ⟨W, hW⟩ := hloc_in_sub
    have hop_in_sub : embedSubinterval lo hle_op core =
        embedSubinterval lo' hle' (embedSubinterval (lo - lo') (by omega) core) := by
      rw [hsub_eq_ring, hsub_eq_ring,
        embedOnRing_subinterval h2b_pos (by omega) lo' (lo - lo') (by omega) core]
      have hsum : lo' + (lo - lo') = lo := by omega
      rw [hsum]
    have hconj_eq :
        Uloc * embedSubinterval lo hle_op core * Ulocᴴ =
        embedSubinterval lo' hle' (W * embedSubinterval (lo - lo') (by omega) core * Wᴴ) := by
      have h1 : Uloc * embedSubinterval lo hle_op core * Ulocᴴ =
          embedSubinterval lo' hle' W * embedSubinterval lo hle_op core *
          (embedSubinterval lo' hle' W)ᴴ := by
        rw [hpart_loc, Matrix.conjTranspose_mul, hW]
        calc
          embedSubinterval lo' hle' W * ((locGates.filter (fun gq => !inSub gq)).map locGateMat).prod *
            embedSubinterval lo hle_op core *
            (((locGates.filter (fun gq => !inSub gq)).map locGateMat).prodᴴ *
              (embedSubinterval lo' hle' W)ᴴ)
              = embedSubinterval lo' hle' W *
                  (((locGates.filter (fun gq => !inSub gq)).map locGateMat).prod *
                    embedSubinterval lo hle_op core) *
                  ((locGates.filter (fun gq => !inSub gq)).map locGateMat).prodᴴ *
                  (embedSubinterval lo' hle' W)ᴴ := by simp [Matrix.mul_assoc]
          _ = embedSubinterval lo' hle' W *
                (embedSubinterval lo hle_op core *
                  (((locGates.filter (fun gq => !inSub gq)).map locGateMat).prod *
                    ((locGates.filter (fun gq => !inSub gq)).map locGateMat).prodᴴ)) *
                (embedSubinterval lo' hle' W)ᴴ := by
              rw [hloc_out_comm]; simp [Matrix.mul_assoc]
          _ = embedSubinterval lo' hle' W * embedSubinterval lo hle_op core *
                (embedSubinterval lo' hle' W)ᴴ := by
              rw [hloc_out_unit, Matrix.mul_one]
      rw [h1, hop_in_sub, hsub_eq_ring, hsub_eq_ring, embedOnRing_conjTranspose,
        embedOnRing_mul h2b_pos (by omega), embedOnRing_mul h2b_pos (by omega), ← hsub_eq_ring]
    exact ⟨by omega, hle', W * embedSubinterval (lo - lo') (by omega) core * Wᴴ, hconj_eq⟩
  exact ⟨hmain_eq, hsupp_out⟩

/-- Multi-layer induction of the causal-cone theorem for `circ.layers`. -/
private theorem circuit_causal_cone_eq {spec : SpinChainSpec} (circ : PeriodicCircuit spec)
    (n : ℕ) (hn : 0 < n) (hbn : circ.b ∣ n) (h3b : 3 * circ.b ≤ n)
    (y : ℕ) (x : Fin circ.b) :
    let S := (circ.layers.map (·.maxGateLen)).sum
    let U := circuitUnitaryOnRing circ n hn
    let op0 : LocalObs (spec.d * spec.d) (2 * circ.b) :=
      embedSubinterval (S + x.val) (by have := circ.hb_support; have := x.isLt; omega)
        (doubledInteraction spec)
    U * embedOnRing hn ⟨(y * circ.b + S + x.val) % n, Nat.mod_lt _ hn⟩ (doubledInteraction spec) * Uᴴ =
      embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ (localCircConj circ circ.layers op0) := by
  intro S U op0
  have hgen : ∀ (ls : List (PeriodicGateLayer (spec.d * spec.d) circ.period))
      (lo hi : ℕ) (hlo_le_hi : lo ≤ hi)
      (hlo_m : (ls.map (·.maxGateLen)).sum ≤ lo)
      (hhi_m : hi + (ls.map (·.maxGateLen)).sum ≤ 2 * circ.b)
      (op : LocalObs (spec.d * spec.d) (2 * circ.b))
      (hsupp : SupportedInInterval lo hi op)
      (acc : LocalObs (spec.d * spec.d) n)
      (term : LocalObs (spec.d * spec.d) n)
      (hacc : acc * term * accᴴ = embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ op),
      let Ures := ls.foldl (fun a layer => layerUnitaryOnRing hn circ.hPeriod layer * a) acc
      Ures * term * Uresᴴ =
        embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ (localCircConj circ ls op) := by
    intro ls
    induction ls with
    | nil =>
      intro _ _ _ _ _ _ _ _ _ hacc
      exact hacc
    | cons layer tl ih =>
      intro lo hi hlo_le_hi hlo_m hhi_m op hsupp acc term hacc
      simp only [List.map_cons, List.sum_cons] at hlo_m hhi_m
      have hstep := layer_causal_cone_eq hn circ.hPeriod circ.hb_pos circ.hb_dvd hbn h3b layer
        y lo hi hlo_le_hi (by omega) (by omega) op hsupp
      simp only [List.foldl_cons, localCircConj]
      apply ih (lo - layer.maxGateLen) (hi + layer.maxGateLen) (by omega) (by omega) (by omega)
        (localLayerUnitary circ.b layer * op * (localLayerUnitary circ.b layer)ᴴ) hstep.2
        (layerUnitaryOnRing hn circ.hPeriod layer * acc) term
      rw [Matrix.conjTranspose_mul]
      calc
        layerUnitaryOnRing hn circ.hPeriod layer * acc * term *
          (accᴴ * (layerUnitaryOnRing hn circ.hPeriod layer)ᴴ)
            = layerUnitaryOnRing hn circ.hPeriod layer * (acc * term * accᴴ) *
              (layerUnitaryOnRing hn circ.hPeriod layer)ᴴ := by simp [Matrix.mul_assoc]
        _ = layerUnitaryOnRing hn circ.hPeriod layer *
              embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ op *
              (layerUnitaryOnRing hn circ.hPeriod layer)ᴴ := by rw [hacc]
        _ = embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩
              (localLayerUnitary circ.b layer * op * (localLayerUnitary circ.b layer)ᴴ) := hstep.1
  have hsupp0 : SupportedInInterval (S + x.val) (S + x.val + spec.r) op0 := by
    have hsub : S + x.val + spec.r - (S + x.val) = spec.r := by omega
    refine ⟨by have := circ.hb_support; have := x.isLt; omega,
            by have := circ.hb_support; have := x.isLt; omega, ?_, ?_⟩
    · let eR : (Fin spec.r → Fin (spec.d * spec.d)) ≃
          (Fin (S + x.val + spec.r - (S + x.val)) → Fin (spec.d * spec.d)) :=
        Equiv.arrowCongr (finCongr hsub.symm) (Equiv.refl _)
      exact Matrix.reindex eR eR (doubledInteraction spec)
    · ext σ τ; unfold op0 embedSubinterval
      split_ifs with h1 h2 h2
      · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.arrowCongr, Equiv.coe_fn_symm_mk]
        congr 1 <;> funext j <;> congr 1 <;> apply Fin.ext <;> simp [finCongr]
      · exfalso; exact h2 (fun k hk => h1 k (by omega))
      · exfalso; exact h1 (fun k hk => h2 k (by omega))
      · rfl
  have hbase : (1 : LocalObs (spec.d * spec.d) n) *
      embedOnRing hn ⟨(y * circ.b + S + x.val) % n, Nat.mod_lt _ hn⟩ (doubledInteraction spec) *
      (1 : LocalObs (spec.d * spec.d) n)ᴴ =
      embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ op0 := by
    simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    have hsub := embedOnRing_subinterval hn (by omega : 2 * circ.b ≤ n) (y * circ.b) (S + x.val)
      (by have := circ.hb_support; have := x.isLt; omega) (doubledInteraction spec)
    simpa [op0, Nat.add_assoc] using hsub.symm
  exact hgen circ.layers (S + x.val) (S + x.val + spec.r) (by omega) (by omega)
    (by have := circ.hb_support; have := x.isLt; omega) op0 hsupp0 1 _ hbase

/-- Local two-block sum `∑ x : Fin b, localCircConj circ circ.layers op0(x)`. -/
private def localEdgeSum (spec : SpinChainSpec) (circ : PeriodicCircuit spec) :
    LocalObs (spec.d * spec.d) (2 * circ.b) :=
  let S := (circ.layers.map (·.maxGateLen)).sum
  ∑ x : Fin circ.b,
    localCircConj circ circ.layers
      (embedSubinterval (S + x.val) (by have := circ.hb_support; have := x.isLt; omega)
        (doubledInteraction spec))

private theorem doubledInteraction_isHermitian (spec : SpinChainSpec) :
    (doubledInteraction spec).IsHermitian := by
  ext σ τ
  change star (doubledInteraction spec τ σ) = doubledInteraction spec σ τ
  unfold doubledInteraction
  simp only [star_add]
  congr 1
  · split_ifs with h1 h2 h2
    · have hE := congrFun (congrFun spec.hp_herm.eq (fun j => (doubledSiteEquiv spec.d (σ j)).1))
        (fun j => (doubledSiteEquiv spec.d (τ j)).1)
      simpa [Matrix.conjTranspose_apply] using hE
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact star_zero ℂ
  · split_ifs with h1 h2 h2
    · have hE := congrFun (congrFun spec.hp_herm.eq (fun j => (doubledSiteEquiv spec.d (σ j)).2))
        (fun j => (doubledSiteEquiv spec.d (τ j)).2)
      simpa [Matrix.conjTranspose_apply] using congrArg star hE
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact star_zero ℂ

private theorem computedEdgeMatrix_isHermitian_cg (spec : SpinChainSpec) (circ : PeriodicCircuit spec) :
    (computedEdgeMatrix spec circ).IsHermitian := by
  unfold computedEdgeMatrix
  dsimp only
  set dDbl := spec.d * spec.d
  set D := dDbl ^ circ.b
  set hD : 0 < D := block_dim_pos spec.hd
  set h3b : 0 < 3 * circ.b := three_mul_b_pos circ
  set S := (circ.layers.map (·.maxGateLen)).sum
  set U := circuitUnitaryOnRing circ (3 * circ.b) h3b
  set raw3b : LocalObs dDbl (3 * circ.b) :=
    ∑ x : Fin circ.b,
      let term := embedOnRing h3b ⟨(S + x.val) % (3 * circ.b), Nat.mod_lt _ h3b⟩
        (doubledInteraction spec)
      U * term * Uᴴ
  have hraw3b : raw3b.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have ht := embedOnRing_isHermitian h3b ⟨(S + x.val) % (3 * circ.b), Nat.mod_lt _ h3b⟩
      (doubledInteraction_isHermitian spec)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ht.eq, Matrix.mul_assoc]
  set rawEdge : LocalObs D 2 := fun σ τ =>
    raw3b (fun k => if hk : k.val < 2 * circ.b then blockedConfigEquiv dDbl circ.b 2 σ ⟨k.val, hk⟩
      else ⟨0, Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)
        (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)⟩)
      (fun k => if hk : k.val < 2 * circ.b then blockedConfigEquiv dDbl circ.b 2 τ ⟨k.val, hk⟩
      else ⟨0, Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)
        (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)⟩)
  have hrawEdge : rawEdge.IsHermitian := Matrix.IsHermitian.submatrix hraw3b _
  have he00 : star (rawEdge (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩)) =
      rawEdge (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) := by
    have := congrFun (congrFun hrawEdge.eq (fun _ => ⟨0, hD⟩)) (fun _ => ⟨0, hD⟩)
    simpa [Matrix.conjTranspose_apply] using this
  change (rawEdge - rawEdge (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) • (1 : LocalObs D 2)).IsHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hrawEdge.eq, he00]

/-- Unitary conjugacy of `blockRingSum hL (computedEdgeMatrix spec circ)` to the shifted
doubled ring Hamiltonian `H_dbl - (L * e00) • 1` (explicitly backing `CLAIM_MAP.tsv` line 14). -/
theorem thm_5_0_circuit_ring_unitary_conjugacy (spec : SpinChainSpec) (circ : PeriodicCircuit spec)
    (L : ℕ) (hL : 3 ≤ L) :
    let dDbl := spec.d * spec.d
    let D := dDbl ^ circ.b
    let n := circ.b * L
    let hn : 0 < n := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos)
      (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL)
    let eL : (Fin L → Fin D) ≃ (Fin n → Fin dDbl) :=
      (blockedConfigEquiv dDbl circ.b L).trans
        (Equiv.arrowCongr (finCongr (Nat.mul_comm L circ.b)) (Equiv.refl (Fin dDbl)))
    let U := circuitUnitaryOnRing circ n hn
    let Hdbl : LocalObs dDbl n := ∑ z : Fin n, embedOnRing hn z (doubledInteraction spec)
    ∃ c : ℝ,
      Matrix.reindex eL eL (blockRingSum hL (computedEdgeMatrix spec circ)) =
        U * (Hdbl - (c : ℂ) • 1) * Uᴴ := by
  intro dDbl D n hn eL U Hdbl
  have hD : 0 < D := block_dim_pos spec.hd
  have h3b : 0 < 3 * circ.b := three_mul_b_pos circ
  have hLpos : 0 < L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL
  -- Step 1: Identify `rawEdge` in `computedEdgeMatrix` with `reindex equiv2b.symm (localEdgeSum spec circ)`.
  let equiv2b : (Fin 2 → Fin D) ≃ (Fin (2 * circ.b) → Fin dDbl) := blockedConfigEquiv dDbl circ.b 2
  let S := (circ.layers.map (·.maxGateLen)).sum
  let U3b := circuitUnitaryOnRing circ (3 * circ.b) h3b
  let raw3b : LocalObs dDbl (3 * circ.b) :=
    ∑ x : Fin circ.b,
      U3b * embedOnRing h3b ⟨(S + x.val) % (3 * circ.b), Nat.mod_lt _ h3b⟩ (doubledInteraction spec) * U3bᴴ
  have hraw3b_eq : raw3b = embedOnRing h3b ⟨0, h3b⟩ (localEdgeSum spec circ) := by
    dsimp only [raw3b, localEdgeSum]
    rw [embedOnRing_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hc := circuit_causal_cone_eq circ (3 * circ.b) h3b ⟨3, by ring⟩ le_rfl 0 x
    simpa [Nat.zero_mul, Nat.zero_add] using hc
  let padTo3b (σ : Fin 2 → Fin D) : Fin (3 * circ.b) → Fin dDbl :=
    fun k =>
      if hk : k.val < 2 * circ.b then equiv2b σ ⟨k.val, hk⟩
      else ⟨0, Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)
        (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)⟩
  let rawEdge : LocalObs D 2 := fun σ τ => raw3b (padTo3b σ) (padTo3b τ)
  have hrawEdge_eq : rawEdge = Matrix.reindex equiv2b.symm equiv2b.symm (localEdgeSum spec circ) := by
    ext σ τ
    change raw3b (padTo3b σ) (padTo3b τ) = localEdgeSum spec circ (equiv2b σ) (equiv2b τ)
    rw [hraw3b_eq]
    unfold embedOnRing
    have hpad_out : ∀ k : Fin (3 * circ.b),
        (∀ j : Fin (2 * circ.b), ringSite (3 * circ.b) h3b ⟨0, h3b⟩ j.val ≠ k) →
        padTo3b σ k = padTo3b τ k := by
      intro k hk
      have hge : ¬ k.val < 2 * circ.b := by
        intro hlt
        exact hk ⟨k.val, hlt⟩ (by apply Fin.ext; simp [ringSite, Nat.mod_eq_of_lt k.isLt])
      simp [padTo3b, hge]
    rw [if_pos hpad_out]
    have harg : ∀ f : Fin 2 → Fin D,
        (fun j : Fin (2 * circ.b) => padTo3b f (ringSite (3 * circ.b) h3b ⟨0, h3b⟩ j.val)) =
        equiv2b f := by
      intro f; funext j
      have hj3 : j.val < 3 * circ.b := lt_of_lt_of_le j.isLt (by omega)
      have hj : (ringSite (3 * circ.b) h3b ⟨0, h3b⟩ j.val).val = j.val := by
        simp [ringSite, Nat.mod_eq_of_lt hj3]
      have hlt : (ringSite (3 * circ.b) h3b ⟨0, h3b⟩ j.val).val < 2 * circ.b := by rw [hj]; exact j.isLt
      simp only [padTo3b, hlt, ↓reduceDIte]
      have hfin : (⟨(ringSite (3 * circ.b) h3b ⟨0, h3b⟩ j.val).val, hlt⟩ : Fin (2 * circ.b)) = j :=
        Fin.ext hj
      rw [hfin]
    rw [harg σ, harg τ]
  let e00 : ℂ := rawEdge (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩)
  have he00_real : e00 = (e00.re : ℂ) := by
    have hraw3b_her : raw3b.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have ht := embedOnRing_isHermitian h3b ⟨(S + x.val) % (3 * circ.b), Nat.mod_lt _ h3b⟩
        (doubledInteraction_isHermitian spec)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, ht.eq, Matrix.mul_assoc]
    have hre : rawEdge.IsHermitian := Matrix.IsHermitian.submatrix hraw3b_her padTo3b
    have hstar : star e00 = e00 := by
      have := congrFun (congrFun hre.eq (fun _ => ⟨0, hD⟩)) (fun _ => ⟨0, hD⟩)
      simpa [Matrix.conjTranspose_apply, e00] using this
    exact Complex.ext rfl (by
      have him := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith)
  -- Step 2: Check how `eL` maps `embedOnRing hLpos y rawEdge` to `embedOnRing hn (y * b) (localEdgeSum)`.
  have hcomp_eq : computedEdgeMatrix spec circ = rawEdge - e00 • 1 := rfl
  have hreindex_edge : ∀ y : Fin L,
      Matrix.reindex eL eL (embedOnRing hLpos y rawEdge) =
        embedOnRing hn ⟨(y.val * circ.b) % n, Nat.mod_lt _ hn⟩ (localEdgeSum spec circ) := by
    intro y
    -- Note `eL σ ⟨k, hk⟩ = finFunctionFinEquiv.symm (σ ⟨k / b, _⟩) ⟨k % b, _⟩`
    have heL_apply : ∀ (σ : Fin L → Fin D) (k : Fin n),
        eL σ k = (finFunctionFinEquiv (m := dDbl) (n := circ.b)).symm
          (σ ⟨k.val / circ.b, Nat.div_lt_of_lt_mul k.isLt⟩)
          ⟨k.val % circ.b, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos)⟩ := by
      intro σ k
      simp [eL, blockedConfigEquiv, finProdFinEquiv, Equiv.arrowCongr, finCongr]
      rfl
    have he2b_apply : ∀ (σ : Fin 2 → Fin D) (j : Fin (2 * circ.b)),
        equiv2b σ j = (finFunctionFinEquiv (m := dDbl) (n := circ.b)).symm
          (σ ⟨j.val / circ.b, Nat.div_lt_of_lt_mul (by have hj := j.isLt; linarith)⟩)
          ⟨j.val % circ.b, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos)⟩ := by
      intro σ j
      simp [equiv2b, blockedConfigEquiv, finProdFinEquiv, Equiv.arrowCongr]
      rfl
    have hblock_idx : ∀ (j : Fin (2 * circ.b)),
        (ringSite n hn ⟨(y.val * circ.b) % n, Nat.mod_lt _ hn⟩ j.val).val / circ.b =
          (ringSite L hLpos y (j.val / circ.b)).val ∧
        (ringSite n hn ⟨(y.val * circ.b) % n, Nat.mod_lt _ hn⟩ j.val).val % circ.b =
          j.val % circ.b := by
      intro j
      have hbpos : 0 < circ.b := Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos
      have hdiv_mod : (y.val * circ.b + j.val) % n =
          ((y.val + j.val / circ.b) % L) * circ.b + j.val % circ.b := by
        have hj_eq : j.val = (j.val / circ.b) * circ.b + j.val % circ.b := (Nat.div_add_mod' j.val circ.b).symm
        have hsum : y.val * circ.b + j.val = (y.val + j.val / circ.b) * circ.b + j.val % circ.b := by
          conv_lhs => rw [hj_eq]
          ring
        rw [hsum]
        have hrem : j.val % circ.b < circ.b := Nat.mod_lt _ hbpos
        have hmul_lt : ((y.val + j.val / circ.b) % L) * circ.b + j.val % circ.b < n := by
          have h1 : (y.val + j.val / circ.b) % L + 1 ≤ L := Nat.mod_lt _ hLpos
          have h2 : ((y.val + j.val / circ.b) % L + 1) * circ.b ≤ L * circ.b :=
            Nat.mul_le_mul_right circ.b h1
          have h3 : L * circ.b = n := Nat.mul_comm L circ.b
          nlinarith
        have hmod_div : (y.val + j.val / circ.b) * circ.b =
            ((y.val + j.val / circ.b) / L) * n + ((y.val + j.val / circ.b) % L) * circ.b := by
          have h0 := (Nat.div_add_mod' (y.val + j.val / circ.b) L).symm
          calc (y.val + j.val / circ.b) * circ.b
              = ((y.val + j.val / circ.b) / L * L + (y.val + j.val / circ.b) % L) * circ.b := by rw [← h0]
            _ = (y.val + j.val / circ.b) / L * (circ.b * L) + (y.val + j.val / circ.b) % L * circ.b := by ring
        rw [hmod_div, Nat.add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmul_lt]
      simp only [ringSite, Nat.mod_add_mod, hdiv_mod]
      constructor
      · rw [Nat.mul_comm _ circ.b, Nat.mul_add_div hbpos, Nat.div_eq_of_lt (Nat.mod_lt _ hbpos), Nat.add_zero]
      · rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
    ext σ' τ'
    obtain ⟨σ, rfl⟩ := eL.surjective σ'
    obtain ⟨τ, rfl⟩ := eL.surjective τ'
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      hrawEdge_eq, embedOnRing]
    have hiff :
        (∀ k : Fin L, (∀ j : Fin 2, ringSite L hLpos y j.val ≠ k) → σ k = τ k) ↔
        (∀ k : Fin n, (∀ j : Fin (2 * circ.b),
          ringSite n hn ⟨(y.val * circ.b) % n, Nat.mod_lt _ hn⟩ j.val ≠ k) → eL σ k = eL τ k) := by
      have hbpos : 0 < circ.b := Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos
      constructor
      · intro h k hk
        rw [heL_apply, heL_apply]
        have hk_blk : σ ⟨k.val / circ.b, Nat.div_lt_of_lt_mul k.isLt⟩ =
            τ ⟨k.val / circ.b, Nat.div_lt_of_lt_mul k.isLt⟩ := by
          apply h
          intro j hj
          let j' : Fin (2 * circ.b) := ⟨j.val * circ.b + k.val % circ.b, by
            have hj2 : j.val < 2 := j.isLt
            have hkr : k.val % circ.b < circ.b := Nat.mod_lt _ hbpos
            nlinarith⟩
          apply hk j'
          apply Fin.ext
          obtain ⟨hbd, hbm⟩ := hblock_idx j'
          have hj'_div : j'.val / circ.b = j.val := by
            dsimp [j']
            rw [Nat.mul_comm _ circ.b, Nat.mul_add_div hbpos, Nat.div_eq_of_lt (Nat.mod_lt _ hbpos), Nat.add_zero]
          have hj'_mod : j'.val % circ.b = k.val % circ.b := by
            dsimp [j']
            rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
          rw [hj'_div] at hbd; rw [hj'_mod] at hbm
          have hj_val : (ringSite L hLpos y j.val).val = k.val / circ.b := congrArg Fin.val hj
          have h1 := (Nat.div_add_mod' (ringSite n hn ⟨(y.val * circ.b) % n, Nat.mod_lt _ hn⟩ j'.val).val circ.b).symm
          have h2 := (Nat.div_add_mod' k.val circ.b).symm
          rw [h1, h2, hbd, hbm, hj_val]
        rw [hk_blk]
      · intro h k hk
        apply (finFunctionFinEquiv (m := dDbl) (n := circ.b)).symm.injective
        funext r
        let k' : Fin n := ⟨k.val * circ.b + r.val, by
          have hkL : k.val < L := k.isLt
          have hr : r.val < circ.b := r.isLt
          have hLb : L * circ.b = n := Nat.mul_comm L circ.b
          nlinarith⟩
        have hk'_div : k'.val / circ.b = k.val := by
          dsimp [k']; rw [Nat.mul_comm _ circ.b, Nat.mul_add_div hbpos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
        have hk'_mod : k'.val % circ.b = r.val := by
          dsimp [k']; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        have hEq := h k' (fun j hj => by
          obtain ⟨hbd, _⟩ := hblock_idx j
          have hdiv := congrArg (fun x : Fin n => x.val / circ.b) hj
          rw [hbd, hk'_div] at hdiv
          have hj2 : j.val / circ.b < 2 := Nat.div_lt_of_lt_mul (by have hj := j.isLt; linarith)
          exact hk ⟨j.val / circ.b, hj2⟩ (Fin.ext hdiv))
        rw [heL_apply, heL_apply] at hEq
        have hdiv_fin : (⟨k'.val / circ.b, Nat.div_lt_of_lt_mul k'.isLt⟩ : Fin L) = k := Fin.ext hk'_div
        have hmod_fin : (⟨k'.val % circ.b, Nat.mod_lt _ hbpos⟩ : Fin circ.b) = r := Fin.ext hk'_mod
        simpa [hdiv_fin, hmod_fin] using hEq
    split_ifs with h1 h2 h2
    · simp only [Equiv.symm_symm]
      have harg : ∀ f : Fin L → Fin D,
          equiv2b (fun j : Fin 2 => f (ringSite L hLpos y j.val)) =
          (fun j : Fin (2 * circ.b) => eL f (ringSite n hn ⟨(y.val * circ.b) % n, Nat.mod_lt _ hn⟩ j.val)) := by
        intro f; funext j; rw [he2b_apply, heL_apply]
        obtain ⟨hbd, hbm⟩ := hblock_idx j
        have hbpos : 0 < circ.b := Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos
        have hd_eq : (⟨(ringSite n hn ⟨(y.val * circ.b) % n, Nat.mod_lt _ hn⟩ j.val).val / circ.b,
            Nat.div_lt_of_lt_mul (ringSite n hn ⟨(y.val * circ.b) % n, Nat.mod_lt _ hn⟩ j.val).isLt⟩ : Fin L) =
            ringSite L hLpos y (j.val / circ.b) := Fin.ext hbd
        have hm_eq : (⟨(ringSite n hn ⟨(y.val * circ.b) % n, Nat.mod_lt _ hn⟩ j.val).val % circ.b,
            Nat.mod_lt _ hbpos⟩ : Fin circ.b) =
            ⟨j.val % circ.b, Nat.mod_lt _ hbpos⟩ := Fin.ext hbm
        rw [hd_eq, hm_eq]
      rw [harg σ, harg τ]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  -- Step 3: Sum over `y : Fin L` and simplify `U * (Hdbl - (L * e00.re) • 1) * Uᴴ`
  refine ⟨(L : ℝ) * e00.re, ?_⟩
  have hsum_comp : blockRingSum hL (computedEdgeMatrix spec circ) =
      (∑ y : Fin L, embedOnRing hLpos y rawEdge) - ((L : ℂ) * e00) • 1 := by
    unfold blockRingSum
    have hsplit : ∀ y : Fin L,
        embedOnRing hLpos y (computedEdgeMatrix spec circ) =
        embedOnRing hLpos y rawEdge - e00 • (1 : LocalObs D L) := by
      intro y
      rw [hcomp_eq]
      have hsub : ∀ A B : LocalObs D 2,
          embedOnRing hLpos y (A - B) = embedOnRing hLpos y A - embedOnRing hLpos y B := by
        intro A B; ext σ τ
        rw [Matrix.sub_apply]
        unfold embedOnRing
        by_cases hc : ∀ k : Fin L, (∀ j : Fin 2, ringSite L hLpos y j.val ≠ k) → σ k = τ k
        · rw [if_pos hc, if_pos hc, if_pos hc]; rfl
        · rw [if_neg hc, if_neg hc, if_neg hc, sub_self]
      have hsm : ∀ (c : ℂ) (A : LocalObs D 2),
          embedOnRing hLpos y (c • A) = c • embedOnRing hLpos y A := by
        intro c A; ext σ τ
        rw [Matrix.smul_apply]
        unfold embedOnRing
        by_cases hc : ∀ k : Fin L, (∀ j : Fin 2, ringSite L hLpos y j.val ≠ k) → σ k = τ k
        · rw [if_pos hc, if_pos hc]; rfl
        · rw [if_neg hc, if_neg hc, smul_zero]
      rw [hsub, hsm, embedOnRing_one]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hsub_all :
      Matrix.reindex eL eL ((∑ y : Fin L, embedOnRing hLpos y rawEdge) - ((L : ℂ) * e00) • 1) =
      (∑ y : Fin L, Matrix.reindex eL eL (embedOnRing hLpos y rawEdge)) - ((L : ℂ) * e00) • 1 := by
    ext σ τ
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.one_apply]
  rw [hsum_comp, hsub_all]
  have hsum_y :
      (∑ y : Fin L, Matrix.reindex eL eL (embedOnRing hLpos y rawEdge)) =
      U * Hdbl * Uᴴ := by
    have h1 : (∑ y : Fin L, Matrix.reindex eL eL (embedOnRing hLpos y rawEdge)) =
        ∑ y : Fin L, embedOnRing hn ⟨(y.val * circ.b) % n, Nat.mod_lt _ hn⟩ (localEdgeSum spec circ) :=
      Finset.sum_congr rfl (fun y _ => hreindex_edge y)
    rw [h1]
    have h2 : ∀ y : Fin L,
        embedOnRing hn ⟨(y.val * circ.b) % n, Nat.mod_lt _ hn⟩ (localEdgeSum spec circ) =
        ∑ x : Fin circ.b,
          U * embedOnRing hn ⟨(y.val * circ.b + S + x.val) % n, Nat.mod_lt _ hn⟩
            (doubledInteraction spec) * Uᴴ := by
      intro y
      dsimp only [localEdgeSum]
      rw [embedOnRing_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      exact (circuit_causal_cone_eq circ n hn ⟨L, rfl⟩
        (Nat.mul_le_mul_right circ.b hL |>.trans_eq (Nat.mul_comm L circ.b)) y.val x).symm
    simp_rw [h2, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    -- Biject `(y : Fin L, x : Fin circ.b) ↦ ⟨(y * b + S + x) % n, _⟩ : Fin n`:
    have hbpos : 0 < circ.b := Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos
    rw [← Fintype.sum_prod_type']
    let f : Fin L × Fin circ.b → Fin n := fun p =>
      ⟨(p.1.val * circ.b + S + p.2.val) % n, Nat.mod_lt _ hn⟩
    have hf_bij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp [Fintype.card_prod, n, Nat.mul_comm]⟩
      intro p₁ p₂ heq
      have hv : (p₁.1.val * circ.b + p₁.2.val + S) % n =
          (p₂.1.val * circ.b + p₂.2.val + S) % n := by
        have h0 := congrArg Fin.val heq
        simpa [f, Nat.add_assoc, Nat.add_comm S] using h0
      have hcancel : (p₁.1.val * circ.b + p₁.2.val) % n =
          (p₂.1.val * circ.b + p₂.2.val) % n :=
        nat_mod_add_cancel hn (by simpa [Nat.add_comm _ S] using hv)
      have hlt1 : p₁.1.val * circ.b + p₁.2.val < n := by
        have h1 := p₁.1.isLt; have h2 := p₁.2.isLt; have hLn : L * circ.b = n := Nat.mul_comm L circ.b; nlinarith
      have hlt2 : p₂.1.val * circ.b + p₂.2.val < n := by
        have h1 := p₂.1.isLt; have h2 := p₂.2.isLt; have hLn : L * circ.b = n := Nat.mul_comm L circ.b; nlinarith
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hcancel
      have hdiv : p₁.1.val = p₂.1.val := by
        have h1 := congrArg (· / circ.b) hcancel
        rw [Nat.mul_comm p₁.1.val circ.b, Nat.mul_comm p₂.1.val circ.b,
          Nat.mul_add_div hbpos, Nat.mul_add_div hbpos,
          Nat.div_eq_of_lt p₁.2.isLt, Nat.div_eq_of_lt p₂.2.isLt] at h1
        omega
      have hmod : p₁.2.val = p₂.2.val := by
        have h1 := congrArg (· % circ.b) hcancel
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt p₁.2.isLt, Nat.mod_eq_of_lt p₂.2.isLt] at h1
        exact h1
      exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
    exact Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)
  rw [hsum_y]
  obtain ⟨hU1, _⟩ := circuitUnitaryOnRing_unitary circ n hn (dvd_mul_of_dvd_left circ.hb_dvd L)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
  congr 1
  rw [he00_real]
  push_cast
  rfl

/-- **The ring of blocks with the edge matrix of the circuit has the first spacing of the ring of the chain.** -/
theorem thm_5_0_circuit_ring_gap_proof (spec : SpinChainSpec) (circ : PeriodicCircuit spec)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ (hH : (blockRingSum hL (computedEdgeMatrix spec circ)).IsHermitian),
      blockRingGap (block_dim_ge_two spec.hd circ.hb_pos) hL hH =
        ringUntwistedGap spec (circ.b * L)
          (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos)
            (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL)) := by
  have hH : (blockRingSum hL (computedEdgeMatrix spec circ)).IsHermitian := by
    unfold blockRingSum
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun x _ =>
      (embedOnRing_isHermitian _ x (computedEdgeMatrix_isHermitian_cg spec circ)).eq)
  refine ⟨hH, ?_⟩
  let dDbl := spec.d * spec.d
  let D := dDbl ^ circ.b
  let n := circ.b * L
  let hn : 0 < n := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL)
  let h1n : 1 ≤ n := hn
  let eL : (Fin L → Fin D) ≃ (Fin n → Fin dDbl) :=
    (blockedConfigEquiv dDbl circ.b L).trans
      (Equiv.arrowCongr (finCongr (Nat.mul_comm L circ.b)) (Equiv.refl (Fin dDbl)))
  let U := circuitUnitaryOnRing circ n hn
  let Hdbl : LocalObs dDbl n := ∑ z : Fin n, embedOnRing hn z (doubledInteraction spec)
  obtain ⟨c, hconj⟩ := thm_5_0_circuit_ring_unitary_conjugacy spec circ L hL
  obtain ⟨hU1, hU2⟩ := circuitUnitaryOnRing_unitary circ n hn (dvd_mul_of_dvd_left circ.hb_dvd L)
  have hHdbl : Hdbl.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun z _ =>
      (embedOnRing_isHermitian hn z (doubledInteraction_isHermitian spec)).eq)
  have hShift : (Hdbl - (c : ℂ) • 1).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hHdbl.eq, Complex.star_def, Complex.conj_ofReal]
  have hReidx : (Matrix.reindex eL eL (blockRingSum hL (computedEdgeMatrix spec circ))).IsHermitian :=
    Matrix.IsHermitian.submatrix hH eL.symm
  have hConjHer : (U * (Hdbl - (c : ℂ) • 1) * Uᴴ).IsHermitian := hconj ▸ hReidx
  -- Step 1: `blockRingGap` equals gap of `Hdbl` via `reindex`, `U * _ * Uᴴ`, and `- c • 1`.
  have hcard_eq : Fintype.card (Fin L → Fin D) = Fintype.card (Fin n → Fin dDbl) :=
    Fintype.card_congr eL
  have hgap_dbl :
      blockRingGap (block_dim_ge_two spec.hd circ.hb_pos) hL hH =
      hHdbl.eigenvalues₀ ⟨Fintype.card (Fin n → Fin dDbl) - 2, by
        rw [← hcard_eq]; exact card_block_ring_sub_two_lt (block_dim_ge_two spec.hd circ.hb_pos) hL⟩ -
      hHdbl.eigenvalues₀ ⟨Fintype.card (Fin n → Fin dDbl) - 1, by
        rw [← hcard_eq]; exact card_block_ring_sub_one_lt (block_dim_ge_two spec.hd circ.hb_pos) hL⟩ := by
    unfold blockRingGap
    have hre2 := hermitian_eigenvalues₀_reindex eL hH hReidx
      ⟨Fintype.card (Fin L → Fin D) - 2, card_block_ring_sub_two_lt (block_dim_ge_two spec.hd circ.hb_pos) hL⟩
    have hre1 := hermitian_eigenvalues₀_reindex eL hH hReidx
      ⟨Fintype.card (Fin L → Fin D) - 1, card_block_ring_sub_one_lt (block_dim_ge_two spec.hd circ.hb_pos) hL⟩
    have hu := hermitian_eigenvalues₀_conj_unitary hShift hU1 hU2 hConjHer
    have hsh := hermitian_eigenvalues₀_sub_real_smul hHdbl c hShift
    have hEqReidx : hReidx.eigenvalues₀ = hConjHer.eigenvalues₀ := by
      ext i; exact hermitian_eigenvalues₀_eq_of_charpoly_eq hReidx hConjHer rfl (by rw [hconj]) i
    rw [hre2, hre1, hEqReidx, hu]
    have hs2 := hsh ⟨Fintype.card (Fin n → Fin dDbl) - 2, by
      rw [← hcard_eq]; exact card_block_ring_sub_two_lt (block_dim_ge_two spec.hd circ.hb_pos) hL⟩
    have hs1 := hsh ⟨Fintype.card (Fin n → Fin dDbl) - 1, by
      rw [← hcard_eq]; exact card_block_ring_sub_one_lt (block_dim_ge_two spec.hd circ.hb_pos) hL⟩
    have hf2 : (⟨Fintype.card (Fin L → Fin D) - 2,
        hcard_eq ▸ card_block_ring_sub_two_lt (block_dim_ge_two spec.hd circ.hb_pos) hL⟩ :
        Fin (Fintype.card (Fin n → Fin dDbl))) =
        ⟨Fintype.card (Fin n → Fin dDbl) - 2, by
          rw [← hcard_eq]; exact card_block_ring_sub_two_lt (block_dim_ge_two spec.hd circ.hb_pos) hL⟩ :=
      Fin.ext (by dsimp only; rw [hcard_eq])
    have hf1 : (⟨Fintype.card (Fin L → Fin D) - 1,
        hcard_eq ▸ card_block_ring_sub_one_lt (block_dim_ge_two spec.hd circ.hb_pos) hL⟩ :
        Fin (Fintype.card (Fin n → Fin dDbl))) =
        ⟨Fintype.card (Fin n → Fin dDbl) - 1, by
          rw [← hcard_eq]; exact card_block_ring_sub_one_lt (block_dim_ge_two spec.hd circ.hb_pos) hL⟩ :=
      Fin.ext (by dsimp only; rw [hcard_eq])
    rw [hf2, hf1, hs2, hs1]
    linarith
  -- Step 2: Reindex `Hdbl` across `(Fin n → Fin (d * d)) ≃ (Fin n → Fin d) × (Fin n → Fin d)`
  -- to match `H_ring ⊗ 1 + 1 ⊗ H_rinḡ`, then invoke `doubled_matrix_gap_eq`
  let eProd : (Fin n → Fin dDbl) ≃ (Fin n → Fin spec.d) × (Fin n → Fin spec.d) :=
    { toFun := fun f => (fun k => (doubledSiteEquiv spec.d (f k)).1,
                         fun k => (doubledSiteEquiv spec.d (f k)).2)
      invFun := fun p k => (doubledSiteEquiv spec.d).symm (p.1 k, p.2 k)
      left_inv := fun f => by funext k; simp
      right_inv := fun p => by cases p; simp }
  let Hring := ringHamiltonian spec n hn (OnSiteSymmetry.one spec)
  have hHring : Hring.IsHermitian := ringHamiltonian_isHermitian spec n hn (OnSiteSymmetry.one spec)
  have htwist_one : ∀ x : Fin n, twistTerm spec n x (OnSiteSymmetry.one spec) = spec.p := by
    intro x
    unfold twistTerm OnSiteSymmetry.one
    have htu : twistUnitary spec.r n x (1 : Matrix (Fin spec.d) (Fin spec.d) ℂ) = 1 := by
      ext σ τ
      unfold twistUnitary
      simp only [Matrix.one_apply]
      by_cases hst : σ = τ
      · subst hst; simp
      · simp only [hst, ↓reduceIte]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hst
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        by_cases hc : n ≤ x.val + j.val
        · simp [hc, Matrix.one_apply, hj]
        · simp [hc, hj]
    simp [htu]
  have hHdbl_prod :
      Matrix.reindex eProd eProd Hdbl =
      fun p q => (if p.2 = q.2 then Hring p.1 q.1 else 0) +
                 (if p.1 = q.1 then star (Hring p.2 q.2) else 0) := by
    ext p q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Hdbl, Hring, ringHamiltonian,
      Matrix.sum_apply, htwist_one]
    have hsum_add :
        (if p.2 = q.2 then ∑ x : Fin n, embedOnRing hn x spec.p p.1 q.1 else 0) +
        (if p.1 = q.1 then star (∑ x : Fin n, embedOnRing hn x spec.p p.2 q.2) else 0) =
        ∑ x : Fin n,
          ((if p.2 = q.2 then embedOnRing hn x spec.p p.1 q.1 else 0) +
           (if p.1 = q.1 then star (embedOnRing hn x spec.p p.2 q.2) else 0)) := by
      rw [Finset.sum_add_distrib, star_sum]
      congr 1 <;> (split_ifs <;> simp)
    rw [hsum_add]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold embedOnRing doubledInteraction
    have hσ1 : (fun j : Fin spec.r => (doubledSiteEquiv spec.d (eProd.symm p (ringSite n hn x j.val))).1) =
        (fun j : Fin spec.r => p.1 (ringSite n hn x j.val)) := by
      funext j; simp [eProd]
    have hσ2 : (fun j : Fin spec.r => (doubledSiteEquiv spec.d (eProd.symm p (ringSite n hn x j.val))).2) =
        (fun j : Fin spec.r => p.2 (ringSite n hn x j.val)) := by
      funext j; simp [eProd]
    have hτ1 : (fun j : Fin spec.r => (doubledSiteEquiv spec.d (eProd.symm q (ringSite n hn x j.val))).1) =
        (fun j : Fin spec.r => q.1 (ringSite n hn x j.val)) := by
      funext j; simp [eProd]
    have hτ2 : (fun j : Fin spec.r => (doubledSiteEquiv spec.d (eProd.symm q (ringSite n hn x j.val))).2) =
        (fun j : Fin spec.r => q.2 (ringSite n hn x j.val)) := by
      funext j; simp [eProd]
    have hout_iff :
        (∀ k : Fin n, (∀ j : Fin spec.r, ringSite n hn x j.val ≠ k) → eProd.symm p k = eProd.symm q k) ↔
        ((∀ k : Fin n, (∀ j : Fin spec.r, ringSite n hn x j.val ≠ k) → p.1 k = q.1 k) ∧
         (∀ k : Fin n, (∀ j : Fin spec.r, ringSite n hn x j.val ≠ k) → p.2 k = q.2 k)) := by
      constructor
      · intro h; refine ⟨fun k hk => ?_, fun k hk => ?_⟩
        · have := congrArg (fun a => (doubledSiteEquiv spec.d a).1) (h k hk)
          simpa [eProd] using this
        · have := congrArg (fun a => (doubledSiteEquiv spec.d a).2) (h k hk)
          simpa [eProd] using this
      · rintro ⟨h1, h2⟩ k hk
        apply (doubledSiteEquiv spec.d).injective
        exact Prod.ext (by simpa [eProd] using h1 k hk) (by simpa [eProd] using h2 k hk)
    have hp2_iff : p.2 = q.2 ↔
        ((∀ k : Fin n, (∀ j : Fin spec.r, ringSite n hn x j.val ≠ k) → p.2 k = q.2 k) ∧
         (fun j : Fin spec.r => p.2 (ringSite n hn x j.val)) = (fun j : Fin spec.r => q.2 (ringSite n hn x j.val))) := by
      constructor
      · intro h; rw [h]; exact ⟨fun _ _ => rfl, rfl⟩
      · rintro ⟨ho, hi⟩; funext k
        by_cases hk : ∃ j : Fin spec.r, ringSite n hn x j.val = k
        · obtain ⟨j, rfl⟩ := hk; exact congrFun hi j
        · push Not at hk; exact ho k hk
    have hp1_iff : p.1 = q.1 ↔
        ((∀ k : Fin n, (∀ j : Fin spec.r, ringSite n hn x j.val ≠ k) → p.1 k = q.1 k) ∧
         (fun j : Fin spec.r => p.1 (ringSite n hn x j.val)) = (fun j : Fin spec.r => q.1 (ringSite n hn x j.val))) := by
      constructor
      · intro h; rw [h]; exact ⟨fun _ _ => rfl, rfl⟩
      · rintro ⟨ho, hi⟩; funext k
        by_cases hk : ∃ j : Fin spec.r, ringSite n hn x j.val = k
        · obtain ⟨j, rfl⟩ := hk; exact congrFun hi j
        · push Not at hk; exact ho k hk
    have hite_comb : ∀ (P Q R S : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S]
        (a b : ℂ),
        (if P ∧ Q then (if R then a else 0) + (if S then star b else 0) else 0) =
        (if Q ∧ R then (if P then a else 0) else 0) +
        (if P ∧ S then star (if Q then b else 0) else 0) := by
      intro P Q R S _ _ _ _ a b
      by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> by_cases hS : S <;>
        simp [hP, hQ, hR, hS]
    simp only [hσ1, hσ2, hτ1, hτ2, hout_iff, hp1_iff, hp2_iff]
    exact hite_comb _ _ _ _ _ _
  obtain ⟨hDblProd, hgap_prod⟩ := doubled_matrix_gap_eq (two_le_card_ringConfig spec n h1n) hHring
  have hReidxProd : (Matrix.reindex eProd eProd Hdbl).IsHermitian :=
    Matrix.IsHermitian.submatrix hHdbl eProd.symm
  have hcardP : Fintype.card (Fin n → Fin dDbl) =
      Fintype.card ((Fin n → Fin spec.d) × (Fin n → Fin spec.d)) := Fintype.card_congr eProd
  have hreP2 := hermitian_eigenvalues₀_reindex eProd hHdbl hReidxProd
    ⟨Fintype.card (Fin n → Fin dDbl) - 2, by
      rw [← hcard_eq]; exact card_block_ring_sub_two_lt (block_dim_ge_two spec.hd circ.hb_pos) hL⟩
  have hreP1 := hermitian_eigenvalues₀_reindex eProd hHdbl hReidxProd
    ⟨Fintype.card (Fin n → Fin dDbl) - 1, by
      rw [← hcard_eq]; exact card_block_ring_sub_one_lt (block_dim_ge_two spec.hd circ.hb_pos) hL⟩
  have hEqProd : hReidxProd.eigenvalues₀ = hDblProd.eigenvalues₀ := by
    ext i; exact hermitian_eigenvalues₀_eq_of_charpoly_eq hReidxProd hDblProd rfl (by rw [hHdbl_prod]) i
  rw [hgap_dbl, hreP2, hreP1, hEqProd]
  have hf2 : (⟨Fintype.card (Fin n → Fin dDbl) - 2,
      hcardP ▸ (by rw [← hcard_eq]; exact card_block_ring_sub_two_lt (block_dim_ge_two spec.hd circ.hb_pos) hL)⟩ :
      Fin (Fintype.card ((Fin n → Fin spec.d) × (Fin n → Fin spec.d)))) =
      ⟨Fintype.card ((Fin n → Fin spec.d) × (Fin n → Fin spec.d)) - 2, by
        rw [Fintype.card_prod]; have h4 := Nat.mul_le_mul (two_le_card_ringConfig spec n h1n)
          (two_le_card_ringConfig spec n h1n); omega⟩ := Fin.ext (by dsimp only; rw [hcardP])
  have hf1 : (⟨Fintype.card (Fin n → Fin dDbl) - 1,
      hcardP ▸ (by rw [← hcard_eq]; exact card_block_ring_sub_one_lt (block_dim_ge_two spec.hd circ.hb_pos) hL)⟩ :
      Fin (Fintype.card ((Fin n → Fin spec.d) × (Fin n → Fin spec.d)))) =
      ⟨Fintype.card ((Fin n → Fin spec.d) × (Fin n → Fin spec.d)) - 1, by
        rw [Fintype.card_prod]; have h4 := Nat.mul_le_mul (two_le_card_ringConfig spec n h1n)
          (two_le_card_ringConfig spec n h1n); omega⟩ := Fin.ext (by dsimp only; rw [hcardP])
  rw [hf2, hf1, hgap_prod]
  rfl

end UniqueGroundState1DSpectralGap
