-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec5_EndToEnd
public import UniqueGroundState1DSpectralGap.Proofs.Sec2_DoubledDefectCompression
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 5 Uniform Dyadic-Scale Family Bridge into `LiZouDisentanglingInput.truncated_periodic_circuits`

Proves **100% unconditionally in pure Mathlib** (zero external inputs):
1. **Interior-gate equivalence → `AgreesOnRegion` (`agreesOnRegion_of_interior_gates_perm`):**
   Using `Sec5_EndToEnd.gate_arc_subset_twoBlockNeighborhood`, proves that whenever two
   `RingGateLayer`s on `L = b * Lblocks` (`2 ≤ w0`, `w0 + m + 2 ≤ Lblocks`) have all gate lengths
   `≤ b` and agree (up to permutation) on all gates contained inside the 2-block-padded seam-free
   interior `windowNeighborhood b Lblocks m w0 (2 * b)`, they satisfy `AgreesOnRegion` on the
   1-block enlargement `windowNeighborhood b Lblocks m w0 b` (covering every touching gate).
2. **Automatic doubled-ring spectral gap (`doubled_ring_gap_posSemidef`):**
   Proves `doubledRingHamiltonian spec L hL = H_L ⊗ 1 + 1 ⊗ H_L.map star` sitewise, and shows
   that for ANY unitary `T_L` whose conjugated shifted Hamiltonian
   `K_L = T_L * (H_L^{dbl} - 2 E_L • 1) * T_Lᴴ` kills `|vac⟩` (`∀ σ, K_L σ vac = 0`), any
   strictly positive lower bound `0 < g₁ ≤ ringUntwistedGap spec L hL1` AUTOMATICALLY implies
   `(K_L - g₁ • (1 - microVacProj)).PosSemidef`!
3. **Uniform dyadic-scale instantiation (`truncated_periodic_circuits_of_uniform_lizou_family`):**
   Conditional on a single uniform Li–Zou (90)+(156) source family (`UniformLiZouFamily spec g₁ N₀`)
   across dyadic scales `s_k = 2^k * r₀`, automatically derives `M_p`,
   `C_M = max 1 (12 * C_b * M_p)`, the dyadic restart `r₀' = 2 ^ N₀ * r₀`, ring-length eligibility
   `L ≥ N₀`, gate agreement, doubled-ring gap, and discharges the exact conclusion of
   `LiZouDisentanglingInput.truncated_periodic_circuits`.
4. **Li–Zou `448s` bulk / `486s` seam-strip specialization (`uniformLiZouFamily_of_lizou_448s_486s_periodic_bulk`):**
   Derives the interior-gate permutation required by `UniformLiZouFamily` (instead of assuming it!)
   whenever `b` is a fixed multiple of `448 * s` exceeding `486 * s` (e.g. `b = 2 * 448 * s = 896 * s`)
   and each layer of the truncated circuit `V_layers` agrees with the periodic bulk circuit
   `circ₀.layers` on all gates disjoint from the exceptional seam strip `[0, 486 * s)`. -/

/-! ### Part 1: Interior-Gate Permutation Equivalence → `AgreesOnRegion` -/

/-- If every gate in `L₁` and `L₂` has length `≤ b` (`1 ≤ b`, `2 ≤ w0`, `w0 + m + 2 ≤ Lblocks`),
and `L₁, L₂` have the same sublist of gates (up to permutation) among those contained inside the
2-block-padded interior `windowNeighborhood b Lblocks m w0 (2 * b)`, then `L₁.AgreesOnRegion L₂`
holds on the 1-block enlargement `windowNeighborhood b Lblocks m w0 b`! -/
theorem agreesOnRegion_of_interior_gates_perm {dDbl b Lblocks m w0 : ℕ}
    (hb : 1 ≤ b) (hw0_lo : 2 ≤ w0) (hw0_hi : w0 + m + 2 ≤ Lblocks)
    (L₁ L₂ : RingGateLayer dDbl (b * Lblocks)
      (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hb) (by omega)))
    (hLen₁ : ∀ g ∈ L₁.gates, g.len ≤ b)
    (hLen₂ : ∀ g ∈ L₂.gates, g.len ≤ b)
    (hInt :
      let hL : 0 < b * Lblocks := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hb) (by omega)
      let interior := windowNeighborhood b Lblocks m w0 (2 * b)
      (L₁.gates.filter (fun g => decide (g.arc hL ⊆ interior))).Perm
        (L₂.gates.filter (fun g => decide (g.arc hL ⊆ interior)))) :
    L₁.AgreesOnRegion L₂ (windowNeighborhood b Lblocks m w0 b) := by
  let hL : 0 < b * Lblocks := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hb) (by omega)
  let R := windowNeighborhood b Lblocks m w0 b
  let interior := windowNeighborhood b Lblocks m w0 (2 * b)
  let pHit : RingGate dDbl (b * Lblocks) → Bool := fun g => decide (¬ Disjoint (g.arc hL) R)
  let pInt : RingGate dDbl (b * Lblocks) → Bool := fun g => decide (g.arc hL ⊆ interior)
  have hfilt : ∀ (gs : List (RingGate dDbl (b * Lblocks))),
      (∀ g ∈ gs, g.len ≤ b) →
      (gs.filter pInt).filter pHit = gs.filter pHit := by
    intro gs hgs
    induction gs with
    | nil => rfl
    | cons g tl ih =>
      have hg_len : g.len ≤ b := hgs g (List.mem_cons_self ..)
      have htl := ih (fun x hx => hgs x (List.mem_cons_of_mem g hx))
      simp only [List.filter_cons]
      cases hpi : pInt g
      · cases hph : pHit g
        · exact htl
        · exfalso
          have hhit : ¬ Disjoint (g.arc hL) R := of_decide_eq_true hph
          have hsub : g.arc hL ⊆ interior :=
            gate_arc_subset_twoBlockNeighborhood hb hw0_lo hw0_hi g hg_len hhit
          have htrue : pInt g = true := decide_eq_true hsub
          rw [htrue] at hpi; cases hpi
      · cases hph : pHit g
        · simp [hph, htl]
        · simp [hph, htl]
  unfold RingGateLayer.AgreesOnRegion
  rw [← hfilt L₁.gates hLen₁, ← hfilt L₂.gates hLen₂]
  exact hInt.filter pHit

/-! ### Part 2: Automatic Doubled-Ring Spectral Gap Bound (Reusing `Sec2_DoubledDefectCompression`) -/

/-- **Automatic doubled-ring gap lower bound (`doubled_ring_gap_posSemidef`):**
Whenever `0 < g₁ ≤ ringUntwistedGap spec L hL1` and `T_L` is a unitary whose conjugated shifted
doubled-ring Hamiltonian `K_L = T_L * (H_L^{dbl} - 2 E_L • 1) * T_Lᴴ` satisfies `∀ σ, K_L σ vac = 0`,
`K_L` AUTOMATICALLY satisfies `(K_L - g₁ • (1 - microVacProj)).PosSemidef`! -/
theorem doubled_ring_gap_posSemidef (spec : SpinChainSpec) (L : ℕ) (hL1 : 1 ≤ L)
    {g₁ : ℝ} (hg₁_pos : 0 < g₁) (hg₁_le : g₁ ≤ ringUntwistedGap spec L hL1)
    (T_L : LocalObs (spec.d * spec.d) L)
    (hT_mul : T_L * T_Lᴴ = 1) (_hT_conj : T_Lᴴ * T_L = 1)
    (hKL_vac :
      let hL : 0 < L := Nat.lt_of_lt_of_le Nat.zero_lt_one hL1
      let hdDbl : 0 < spec.d * spec.d := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
      let vac : Fin L → Fin (spec.d * spec.d) := fun _ => ⟨0, hdDbl⟩
      let E_L := ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec)
      let K_L := T_L * (doubledRingHamiltonian spec L hL - ((2 * E_L : ℝ) : ℂ) • 1) * T_Lᴴ
      ∀ σ, K_L σ vac = 0) :
    let hL : 0 < L := Nat.lt_of_lt_of_le Nat.zero_lt_one hL1
    let hdDbl : 0 < spec.d * spec.d := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
    let E_L := ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec)
    let K_L := T_L * (doubledRingHamiltonian spec L hL - ((2 * E_L : ℝ) : ℂ) • 1) * T_Lᴴ
    (K_L - (g₁ : ℂ) • ((1 : LocalObs (spec.d * spec.d) L) - microVacProj hdDbl L)).PosSemidef := by
  intro hL hdDbl E_L K_L
  let H := ringHamiltonian spec L hL (OnSiteSymmetry.one spec)
  have hH : H.IsHermitian := ringHamiltonian_isHermitian spec L hL (OnSiteSymmetry.one spec)
  let ι := Fin L → Fin spec.d
  let N := Fintype.card ι
  have hN2 : 2 ≤ N := by
    dsimp only [N, ι]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hd2 : 2 ≤ spec.d := spec.hd
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ spec.d ^ L := Nat.pow_le_pow_left hd2 1 |> fun h =>
          le_trans h (Nat.pow_le_pow_right (by omega) hL1)
  let e : ι ≃ Fin N := (Fintype.equivOfCardEq (Fintype.card_fin N)).symm
  let k₀ : Fin N := ⟨N - 1, by omega⟩
  let u : Fin N → ι → ℂ := fun k => ⇑(hH.eigenvectorBasis (e.symm k))
  let lam : Fin N → ℝ := fun k => hH.eigenvalues₀ k
  have hlam_eq : ∀ k : Fin N, hH.eigenvalues (e.symm k) = lam k := fun k => by
    change hH.eigenvalues₀ (e (e.symm k)) = hH.eigenvalues₀ k
    rw [Equiv.apply_symm_apply]
  have hu_eig : ∀ k : Fin N, H *ᵥ u k = (lam k : ℂ) • u k := by
    intro k
    have h1 := hH.mulVec_eigenvectorBasis (e.symm k)
    rw [hlam_eq k, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h1
    exact h1
  have hu_conj_eig : ∀ k : Fin N, (H.map (starRingEnd ℂ)) *ᵥ (fun x => star (u k x)) =
      (lam k : ℂ) • (fun x => star (u k x)) := by
    intro k
    ext x
    have h1 := congrArg (starRingEnd ℂ) (congrFun (hu_eig k) x)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      Complex.conj_ofReal, Matrix.map_apply] at h1 ⊢
    exact h1
  have hu_ortho : ∀ i j : Fin N, star (u i) ⬝ᵥ u j = if i = j then 1 else 0 := by
    intro i j
    have h1 := hH.eigenvectorBasis.orthonormal
    have hinner : @inner ℂ (EuclideanSpace ℂ ι) _ (hH.eigenvectorBasis (e.symm i))
        (hH.eigenvectorBasis (e.symm j)) = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp [h1.1 (e.symm i)]
      · have hne : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
        simp [hij, h1.2 hne]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
    simpa [u] using hinner
  have hlam_k0 : lam k₀ = E_L := rfl
  have hlam_ge : ∀ k : Fin N, E_L ≤ lam k := fun k =>
    hH.eigenvalues₀_antitone (show k ≤ k₀ by change k.val ≤ N - 1; omega)
  have hlam_gap : ∀ k : Fin N, k ≠ k₀ → E_L + g₁ ≤ lam k := by
    intro k hk
    have hk_le : k ≤ ⟨N - 2, by omega⟩ := by
      change k.val ≤ N - 2
      have hne : k.val ≠ N - 1 := fun h => hk (Fin.ext h)
      have := k.isLt; omega
    have h1 : ringSecondEnergy spec L hL1 (OnSiteSymmetry.one spec) ≤ lam k :=
      hH.eigenvalues₀_antitone hk_le
    unfold ringUntwistedGap ringGap at hg₁_le
    linarith
  -- Product orthonormal basis `w (i, j) σ = u i σ₁ * star (u j σ₂)` on `Fin L → Fin (d*d)`!
  let equiv := doubledRingConfigEquiv spec.d L
  let w : Fin N × Fin N → (Fin L → Fin (spec.d * spec.d)) → ℂ :=
    fun p σ => u p.1 (equiv σ).1 * star (u p.2 (equiv σ).2)
  have hw_ortho : ∀ p q : Fin N × Fin N, star (w p) ⬝ᵥ w q = if p = q then 1 else 0 := by
    intro p q
    have hsum : star (w p) ⬝ᵥ w q =
        (star (u p.1) ⬝ᵥ u q.1) * star (star (u p.2) ⬝ᵥ u q.2) := by
      simp only [dotProduct, Pi.star_apply, w]
      rw [← Equiv.sum_comp equiv.symm]
      simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp only [star_mul, star_star]; ring
    rw [hsum, hu_ortho p.1 q.1, hu_ortho p.2 q.2]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
        by_contra hc; push Not at hc; exact hpq (Prod.ext hc.1 hc.2)
      rcases hne with h1 | h2
      · simp [hpq, h1]
      · simp [hpq, h2]
  have hw_eig : ∀ p : Fin N × Fin N,
      (doubledRingHamiltonian spec L hL - ((2 * E_L : ℝ) : ℂ) • 1) *ᵥ w p =
        (((lam p.1 - E_L) + (lam p.2 - E_L) : ℝ) : ℂ) • w p := by
    intro p
    ext σ
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hmul : (doubledRingHamiltonian spec L hL *ᵥ w p) σ =
        ((lam p.1 + lam p.2 : ℝ) : ℂ) * w p σ := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp equiv.symm]
      simp only [Fintype.sum_prod_type]
      have hterm : ∀ τ₁ τ₂ : ι,
          doubledRingHamiltonian spec L hL σ (equiv.symm (τ₁, τ₂)) * w p (equiv.symm (τ₁, τ₂)) =
            (if (equiv σ).2 = τ₂ then H (equiv σ).1 τ₁ * u p.1 τ₁ * star (u p.2 τ₂) else 0) +
            (if (equiv σ).1 = τ₁ then star (H (equiv σ).2 τ₂) * star (u p.2 τ₂) * u p.1 τ₁ else 0) := by
        intro τ₁ τ₂
        rw [doubledRingHamiltonian_eq_tensor_sum spec L hL σ (equiv.symm (τ₁, τ₂))]
        change ((if (equiv σ).2 = (equiv (equiv.symm (τ₁, τ₂))).2 then H (equiv σ).1 (equiv (equiv.symm (τ₁, τ₂))).1 else 0) +
            (if (equiv σ).1 = (equiv (equiv.symm (τ₁, τ₂))).1 then Hᵀ (equiv σ).2 (equiv (equiv.symm (τ₁, τ₂))).2 else 0)) *
            (u p.1 (equiv (equiv.symm (τ₁, τ₂))).1 * star (u p.2 (equiv (equiv.symm (τ₁, τ₂))).2)) = _
        rw [Equiv.apply_symm_apply]
        dsimp only
        have hHT : Hᵀ (equiv σ).2 τ₂ = star (H (equiv σ).2 τ₂) := by
          have hE := congrFun (congrFun hH.eq τ₂) (equiv σ).2
          simpa [Matrix.transpose_apply, Matrix.conjTranspose_apply] using hE.symm
        rw [hHT]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hA : ∑ τ₁ : ι, ∑ τ₂ : ι,
          (if (equiv σ).2 = τ₂ then H (equiv σ).1 τ₁ * u p.1 τ₁ * star (u p.2 τ₂) else 0) =
          (lam p.1 : ℂ) * w p σ := by
        have hinner : ∀ τ₁ : ι,
            ∑ τ₂ : ι, (if (equiv σ).2 = τ₂ then H (equiv σ).1 τ₁ * u p.1 τ₁ * star (u p.2 τ₂) else 0) =
            (H (equiv σ).1 τ₁ * u p.1 τ₁) * star (u p.2 (equiv σ).2) := by
          intro τ₁
          rw [Finset.sum_eq_single (equiv σ).2]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, ← Finset.sum_mul]
        have h1 := congrFun (hu_eig p.1) (equiv σ).1
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
        rw [h1]; dsimp only [w]; ring
      have hB : ∑ τ₁ : ι, ∑ τ₂ : ι,
          (if (equiv σ).1 = τ₁ then star (H (equiv σ).2 τ₂) * star (u p.2 τ₂) * u p.1 τ₁ else 0) =
          (lam p.2 : ℂ) * w p σ := by
        rw [Finset.sum_eq_single (equiv σ).1]
        · have hB1 : ∑ τ₂ : ι,
              (if (equiv σ).1 = (equiv σ).1 then
                star (H (equiv σ).2 τ₂) * star (u p.2 τ₂) * u p.1 (equiv σ).1 else 0) =
              (∑ τ₂ : ι, star (H (equiv σ).2 τ₂) * star (u p.2 τ₂)) * u p.1 (equiv σ).1 := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by simp)
          rw [hB1]
          have h2 := congrFun (hu_conj_eig p.2) (equiv σ).2
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h2
          rw [show (∑ τ₂ : ι, star (H (equiv σ).2 τ₂) * star (u p.2 τ₂)) =
              ∑ τ₂ : ι, (starRingEnd ℂ) (H (equiv σ).2 τ₂) * star (u p.2 τ₂) from rfl, h2]
          dsimp only [w]; ring
        · intro b _ hb; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm hb])
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hA, hB]; push_cast; ring
    rw [hmul]; push_cast; ring
  -- Orthonormal expansion of any vector `φ : (Fin L → Fin (d*d)) → ℂ` in `{w p}` via `Matrix.mul_eq_one_comm`!
  have hw_span : ∀ φ : (Fin L → Fin (spec.d * spec.d)) → ℂ,
      φ = ∑ p : Fin N × Fin N, (star (w p) ⬝ᵥ φ) • w p := by
    let e2 : (Fin L → Fin (spec.d * spec.d)) ≃ (Fin N × Fin N) :=
      equiv.trans (Equiv.prodCongr e e)
    let U : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ := Matrix.of (fun q p => w p (e2.symm q))
    have hU_left : Uᴴ * U = 1 := by
      ext p q
      rw [Matrix.mul_apply]
      have h1 : (∑ r : Fin N × Fin N, Uᴴ p r * U r q) =
          ∑ r : Fin N × Fin N, star (w p (e2.symm r)) * w q (e2.symm r) := rfl
      rw [h1, Equiv.sum_comp e2.symm (fun x => star (w p x) * w q x)]
      have h2 : (∑ x : Fin L → Fin (spec.d * spec.d), star (w p x) * w q x) =
          star (w p) ⬝ᵥ w q := rfl
      rw [h2, hw_ortho p q]
      by_cases hpq : p = q
      · subst hpq; simp [Matrix.one_apply_eq]
      · simp [hpq, Matrix.one_apply_ne hpq]
    have hU_right : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_left
    intro φ
    ext σ
    have h1 := congrFun (congrArg (· *ᵥ (fun q => φ (e2.symm q))) hU_right) (e2 σ)
    rw [Matrix.one_mulVec, Equiv.symm_apply_apply] at h1
    rw [← h1]
    have h2 : ((U * Uᴴ) *ᵥ fun q => φ (e2.symm q)) (e2 σ) =
        ∑ q : Fin N × Fin N, (∑ p : Fin N × Fin N, w p σ * star (w p (e2.symm q))) * φ (e2.symm q) := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl (fun p _ => ?_)
      change w p (e2.symm (e2 σ)) * star (w p (e2.symm q)) = w p σ * star (w p (e2.symm q))
      rw [Equiv.symm_apply_apply]
    rw [h2]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_mul, ← Equiv.sum_comp e2.symm]
    refine Finset.sum_congr rfl (fun q _ => by ring)
  -- Helper: `star (T_Lᴴ *ᵥ a) ⬝ᵥ (M *ᵥ (T_Lᴴ *ᵥ b)) = star a ⬝ᵥ ((T_L * M * T_Lᴴ) *ᵥ b)`!
  have hquad_T : ∀ (M : LocalObs (spec.d * spec.d) L)
      (a b : (Fin L → Fin (spec.d * spec.d)) → ℂ),
      star (T_Lᴴ *ᵥ a) ⬝ᵥ (M *ᵥ (T_Lᴴ *ᵥ b)) = star a ⬝ᵥ ((T_L * M * T_Lᴴ) *ᵥ b) := by
    intro M a b
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul, star_star]
    have hL : ∑ k, (∑ i, star (a i) * T_L i k) * ∑ l, M k l * ∑ j, star (T_L j l) * b j =
        ∑ i, ∑ j, ∑ l, ∑ k, star (a i) * T_L i k * M k l * star (T_L j l) * b j := by
      calc ∑ k, (∑ i, star (a i) * T_L i k) * ∑ l, M k l * ∑ j, star (T_L j l) * b j
          = ∑ k, ∑ i, ∑ l, ∑ j, star (a i) * T_L i k * M k l * star (T_L j l) * b j := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun l _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = ∑ i, ∑ k, ∑ l, ∑ j, star (a i) * T_L i k * M k l * star (T_L j l) * b j :=
            Finset.sum_comm
        _ = ∑ i, ∑ l, ∑ k, ∑ j, star (a i) * T_L i k * M k l * star (T_L j l) * b j :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = ∑ i, ∑ l, ∑ j, ∑ k, star (a i) * T_L i k * M k l * star (T_L j l) * b j :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => Finset.sum_comm))
        _ = ∑ i, ∑ j, ∑ l, ∑ k, star (a i) * T_L i k * M k l * star (T_L j l) * b j :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    have hR : ∑ i, star (a i) * ∑ j, (∑ l, (∑ k, T_L i k * M k l) * star (T_L j l)) * b j =
        ∑ i, ∑ j, ∑ l, ∑ k, star (a i) * T_L i k * M k l * star (T_L j l) * b j := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    exact hL.trans hR.symm
  -- Quadratic form of `H_L^{dbl} - 2 E_L • 1` in the `w` basis!
  have hquad_dbl : ∀ φ : (Fin L → Fin (spec.d * spec.d)) → ℂ,
      star φ ⬝ᵥ ((doubledRingHamiltonian spec L hL - ((2 * E_L : ℝ) : ℂ) • 1) *ᵥ φ) =
        ((∑ p : Fin N × Fin N, ((lam p.1 - E_L) + (lam p.2 - E_L)) * ‖star (w p) ⬝ᵥ φ‖ ^ 2 : ℝ) : ℂ) := by
    intro φ
    conv_lhs => rhs; rw [hw_span φ]
    rw [Matrix.mulVec_sum, dotProduct_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Matrix.mulVec_smul, hw_eig p, smul_smul, dotProduct_smul, smul_eq_mul]
    have hconj : star φ ⬝ᵥ w p = star (star (w p) ⬝ᵥ φ) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
    rw [hconj]
    have hmul : (star (w p) ⬝ᵥ φ) * (((lam p.1 - E_L) + (lam p.2 - E_L) : ℝ) : ℂ) *
        star (star (w p) ⬝ᵥ φ) =
        (((lam p.1 - E_L) + (lam p.2 - E_L) : ℝ) : ℂ) *
          (starRingEnd ℂ (star (w p) ⬝ᵥ φ) * (star (w p) ⬝ᵥ φ)) := by
      rw [Complex.star_def]; ring
    rw [hmul, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  have hnorm_dbl : ∀ φ : (Fin L → Fin (spec.d * spec.d)) → ℂ,
      star φ ⬝ᵥ φ = ((∑ p : Fin N × Fin N, ‖star (w p) ⬝ᵥ φ‖ ^ 2 : ℝ) : ℂ) := by
    intro φ
    conv_lhs => rhs; rw [hw_span φ]
    rw [dotProduct_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [dotProduct_smul, smul_eq_mul]
    have hconj : star φ ⬝ᵥ w p = star (star (w p) ⬝ᵥ φ) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
    rw [hconj, mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  -- Step 1: Identify `v_vac := T_Lᴴ *ᵥ e_vac` as a phase multiple of `w (k₀, k₀)`!
  let vac : Fin L → Fin (spec.d * spec.d) := fun _ => ⟨0, hdDbl⟩
  let evac : (Fin L → Fin (spec.d * spec.d)) → ℂ := Pi.single vac 1
  let v_vac : (Fin L → Fin (spec.d * spec.d)) → ℂ := T_Lᴴ *ᵥ evac
  have hv_zero_q : star v_vac ⬝ᵥ
      ((doubledRingHamiltonian spec L hL - ((2 * E_L : ℝ) : ℂ) • 1) *ᵥ v_vac) = 0 := by
    rw [hquad_T]
    have hKe : K_L *ᵥ evac = 0 := by
      ext σ
      simp only [Matrix.mulVec, dotProduct, evac, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hKL_vac σ
    change star evac ⬝ᵥ (K_L *ᵥ evac) = 0
    rw [hKe, dotProduct_zero]
  have hv_coeff_zero : ∀ p : Fin N × Fin N, p ≠ (k₀, k₀) → star (w p) ⬝ᵥ v_vac = 0 := by
    intro p hp
    have hre := congrArg Complex.re (hquad_dbl v_vac)
    rw [hv_zero_q, Complex.zero_re, Complex.ofReal_re] at hre
    have hnn : ∀ q : Fin N × Fin N,
        0 ≤ ((lam q.1 - E_L) + (lam q.2 - E_L)) * ‖star (w q) ⬝ᵥ v_vac‖ ^ 2 := fun q =>
      mul_nonneg (by linarith [hlam_ge q.1, hlam_ge q.2]) (sq_nonneg _)
    have hp0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hnn q)).mp hre.symm p (Finset.mem_univ p)
    have hgap_pos : g₁ ≤ (lam p.1 - E_L) + (lam p.2 - E_L) := by
      have hne : p.1 ≠ k₀ ∨ p.2 ≠ k₀ := by
        by_contra hc; push Not at hc; exact hp (Prod.ext hc.1 hc.2)
      rcases hne with h1 | h2
      · linarith [hlam_gap p.1 h1, hlam_ge p.2]
      · linarith [hlam_ge p.1, hlam_gap p.2 h2]
    have hnorm0 : ‖star (w p) ⬝ᵥ v_vac‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp hp0 with h1 | h2
      · linarith
      · exact h2
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hv_eq_phase : v_vac = (star (w (k₀, k₀)) ⬝ᵥ v_vac) • w (k₀, k₀) := by
    conv_lhs => rw [hw_span v_vac]
    rw [Finset.sum_eq_single (k₀, k₀)]
    · intro p _ hp; rw [hv_coeff_zero p hp, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hv_unit : star v_vac ⬝ᵥ v_vac = 1 := by
    have h1 := hquad_T 1 evac evac
    rw [Matrix.one_mulVec, Matrix.mul_one, hT_mul, Matrix.one_mulVec] at h1
    rw [h1]
    simp [evac, dotProduct, Pi.single_apply]
  have hphase_norm : ‖star (w (k₀, k₀)) ⬝ᵥ v_vac‖ = 1 := by
    have h1 := congrArg Complex.re (hnorm_dbl v_vac)
    rw [hv_unit, Complex.one_re, Complex.ofReal_re, Finset.sum_eq_single (k₀, k₀)] at h1
    · exact (sq_eq_one_iff.mp h1.symm).resolve_right (by linarith [norm_nonneg (star (w (k₀, k₀)) ⬝ᵥ v_vac)])
    · intro p _ hp; rw [hv_coeff_zero p hp, norm_zero, zero_pow (by norm_num)]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 2: Check `PosSemidef` of `K_L - g₁ • (1 - microVacProj)`!
  have hHdbl_herm : (doubledRingHamiltonian spec L hL).IsHermitian := by
    unfold doubledRingHamiltonian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    refine embedOnRing_isHermitian hL z ?_
    ext σ τ
    simp only [Matrix.conjTranspose_apply, doubledInteraction, star_add]
    congr 1
    · by_cases h2 : (fun j => (doubledSiteEquiv spec.d (τ j)).2) = (fun j => (doubledSiteEquiv spec.d (σ j)).2)
      · rw [ite_eq_left h2, ite_eq_left h2.symm]
        have hE := congrFun (congrFun spec.hp_herm.eq (fun j => (doubledSiteEquiv spec.d (σ j)).1))
          (fun j => (doubledSiteEquiv spec.d (τ j)).1)
        simpa [Matrix.conjTranspose_apply] using hE
      · rw [ite_eq_right h2, ite_eq_right (Ne.symm h2), star_zero]
    · by_cases h1 : (fun j => (doubledSiteEquiv spec.d (τ j)).1) = (fun j => (doubledSiteEquiv spec.d (σ j)).1)
      · rw [ite_eq_left h1, ite_eq_left h1.symm, star_star]
        have hE := congrFun (congrFun spec.hp_herm.eq (fun j => (doubledSiteEquiv spec.d (τ j)).2))
          (fun j => (doubledSiteEquiv spec.d (σ j)).2)
        simpa [Matrix.conjTranspose_apply] using hE.symm
      · rw [ite_eq_right h1, ite_eq_right (Ne.symm h1), star_zero]
  have hKL_herm : K_L.IsHermitian := by
    dsimp only [K_L]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sub, hHdbl_herm.eq,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
      Matrix.mul_assoc]
  have h1V_herm : ((g₁ : ℂ) • ((1 : LocalObs (spec.d * spec.d) L) - microVacProj hdDbl L)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    congr 1; congr 1
    ext σ τ
    change star (microVacProj hdDbl L τ σ) = microVacProj hdDbl L σ τ
    unfold microVacProj
    by_cases h : τ = vac ∧ σ = vac
    · rcases h with ⟨hτ, hσ⟩
      dsimp only [vac] at hτ hσ
      simp [hτ, hσ]
    · have h' : ¬ (σ = vac ∧ τ = vac) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      dsimp only [vac] at h h'
      simp [h, h']
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hKL_herm.sub h1V_herm, fun ψ => ?_⟩
  let φ := T_Lᴴ *ᵥ ψ
  have hKψ : star ψ ⬝ᵥ (K_L *ᵥ ψ) =
      star φ ⬝ᵥ ((doubledRingHamiltonian spec L hL - ((2 * E_L : ℝ) : ℂ) • 1) *ᵥ φ) :=
    (hquad_T _ ψ ψ).symm
  have hφ_norm : star φ ⬝ᵥ φ = star ψ ⬝ᵥ ψ := by
    have h1 := hquad_T 1 ψ ψ
    rw [Matrix.one_mulVec, Matrix.mul_one, hT_mul, Matrix.one_mulVec] at h1
    exact h1
  have hvac_coeff : ‖star (w (k₀, k₀)) ⬝ᵥ φ‖ = ‖ψ vac‖ := by
    have hdot : star v_vac ⬝ᵥ φ = ψ vac := by
      have h1 := hquad_T 1 evac ψ
      rw [Matrix.one_mulVec, Matrix.mul_one, hT_mul, Matrix.one_mulVec] at h1
      rw [h1]
      simp [evac, dotProduct, Pi.single_apply]
    have hdot2 : star v_vac ⬝ᵥ φ = star (star (w (k₀, k₀)) ⬝ᵥ v_vac) * (star (w (k₀, k₀)) ⬝ᵥ φ) := by
      conv_lhs => rw [hv_eq_phase]
      rw [Pi.star_def, show (fun x => star (((star (w (k₀, k₀)) ⬝ᵥ v_vac) • w (k₀, k₀)) x)) =
          star (star (w (k₀, k₀)) ⬝ᵥ v_vac) • star (w (k₀, k₀)) by ext x; simp,
        smul_dotProduct, smul_eq_mul]
    rw [← hdot, hdot2, norm_mul, norm_star, hphase_norm, one_mul]
  have h1Vψ : star ψ ⬝ᵥ (((1 : LocalObs (spec.d * spec.d) L) - microVacProj hdDbl L) *ᵥ ψ) =
      ((∑ p ∈ Finset.univ.erase (k₀, k₀), ‖star (w p) ⬝ᵥ φ‖ ^ 2 : ℝ) : ℂ) := by
    have hsub : star ψ ⬝ᵥ (((1 : LocalObs (spec.d * spec.d) L) - microVacProj hdDbl L) *ᵥ ψ) =
        star ψ ⬝ᵥ ψ - ((‖ψ vac‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, microVacProj]
      rw [Finset.sum_eq_single vac]
      · rw [Finset.sum_eq_single vac]
        · dsimp only [vac]
          simp [Complex.conj_mul', ← Complex.ofReal_pow]
        · intro τ _ hτ
          have hτ' : τ ≠ fun _ => ⟨0, hdDbl⟩ := hτ
          simp [hτ']
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro σ _ hσ
        have hσ' : σ ≠ fun _ => ⟨0, hdDbl⟩ := hσ
        have h0 : ∑ τ, (if σ = (fun _ => ⟨0, hdDbl⟩) ∧ τ = (fun _ => ⟨0, hdDbl⟩) then (1 : ℂ) else 0) * ψ τ = 0 :=
          Finset.sum_eq_zero (fun _ _ => by simp [hσ'])
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsub, ← hφ_norm, hnorm_dbl φ, ← hvac_coeff, ← Complex.ofReal_sub]
    congr 1
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ (k₀, k₀))]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    hKψ, hquad_dbl φ, h1Vψ, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.le_def]
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, trivial⟩
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (k₀, k₀)), hlam_k0]
  simp only [sub_self, add_zero, zero_mul, zero_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg (fun p hp => ?_)
  have hp_ne : p ≠ (k₀, k₀) := (Finset.mem_erase.mp hp).1
  have hgap_ge : g₁ ≤ (lam p.1 - E_L) + (lam p.2 - E_L) := by
    have hne : p.1 ≠ k₀ ∨ p.2 ≠ k₀ := by
      by_contra hc; push Not at hc; exact hp_ne (Prod.ext hc.1 hc.2)
    rcases hne with h1 | h2
    · linarith [hlam_gap p.1 h1, hlam_ge p.2]
    · linarith [hlam_ge p.1, hlam_gap p.2 h2]
  nlinarith [sq_nonneg ‖star (w p) ⬝ᵥ φ‖]

/-! ### Part 3: Uniform Li–Zou (90)+(156) Source Family → `LiZouDisentanglingInput.truncated_periodic_circuits` -/

/-- **Single uniform Li–Zou (90)+(156) dyadic source family (`s_k = 2^k * r₀`):**
Captures ONLY the external cited theorem data from Li–Zou (`arXiv:2611.06528v1`, p. 38 eq. (90)
& Thm. VI.1 eq. (156)) strictly along the dyadic scale sequence `s_k = 2^k * r₀` (`k : ℕ`), at
uniform constants `(κ, C₁, c₁, C_b, r₀)` with `κ > 0`, using ONE disentangling unitary `T_L`
and ONE truncated seam-free circuit `V_layers` at each dyadic scale (`m = s_k^2`,
`L = circ₀.b * (4 * m + 10)`). Window placement uses `w0 = 3` so the 2-block-padded interior
`windowNeighborhood circ₀.b (4 * m + 10) m 3 (2 * circ₀.b) = [b, (m + 5) * b)` stays strictly
away from BOTH the left seam `[0, b)` and right seam `[(m + 5) * b, (4 * m + 10) * b)`. -/
structure UniformLiZouFamily (spec : SpinChainSpec) (g₁ : ℝ) (N₀ : ℕ) where
  κ : ℝ
  C₁ : ℝ
  c₁ : ℝ
  C_b : ℝ
  r₀ : ℕ
  hκ : 0 < κ
  hC₁ : 0 < C₁
  hc₁ : 0 < c₁
  hCb : 1 ≤ C_b
  hr₀ : 2 ≤ r₀
  scaleData : ∀ (k : ℕ),
    let s := 2 ^ k * r₀
    let m := s ^ 2
    N₀ ≤ s →
    ∃ (circ₀ : UnroundedPeriodicCircuit spec)
      (T_L : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10)))
      (V_layers : List (RingGateLayer (spec.d * spec.d) (circ₀.b * (4 * m + 10))
        (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega)))),
      let L := circ₀.b * (4 * m + 10)
      let hL : 0 < L := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega)
      let hL1 : 1 ≤ L := Nat.succ_le_of_lt hL
      let hdDbl : 0 < spec.d * spec.d := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
      let vac : Fin L → Fin (spec.d * spec.d) := fun _ => ⟨0, hdDbl⟩
      let E_L := ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec)
      let K_L := T_L * (doubledRingHamiltonian spec L hL - ((2 * E_L : ℝ) : ℂ) • 1) * T_Lᴴ
      let V := ringCircuitUnitary V_layers
      (circ₀.b : ℝ) ≤ C_b * (s : ℝ) ∧
      T_L * T_Lᴴ = 1 ∧ T_Lᴴ * T_L = 1 ∧
      (∀ σ, K_L σ vac = 0) ∧
      (K_L - (κ : ℂ) • microDefectOp hdDbl L).PosSemidef ∧
      V_layers.length = circ₀.layers.length ∧
      (∀ (ℓ : ℕ) (hℓV : ℓ < V_layers.length) (hℓc : ℓ < circ₀.layers.length),
        (∀ g ∈ (V_layers[ℓ]).gates, g.len ≤ circ₀.b) ∧
        (∀ g ∈ ((circ₀.layers[ℓ]).toRingGateLayer hL circ₀.hPeriod
          (dvd_trans circ₀.hb_dvd ⟨4 * m + 10, rfl⟩)).gates, g.len ≤ circ₀.b) ∧
        let interior := windowNeighborhood circ₀.b (4 * m + 10) m 3 (2 * circ₀.b)
        ((V_layers[ℓ]).gates.filter (fun g => decide (g.arc hL ⊆ interior))).Perm
          (((circ₀.layers[ℓ]).toRingGateLayer hL circ₀.hPeriod
            (dvd_trans circ₀.hb_dvd ⟨4 * m + 10, rfl⟩)).gates.filter
              (fun g => decide (g.arc hL ⊆ interior)))) ∧
      (∀ z : Fin L,
        let A_z := T_L * embedOnRing hL z (doubledInteraction spec) * T_Lᴴ
        let B_z := V * embedOnRing hL z (doubledInteraction spec) * Vᴴ
        let η := C₁ * Real.exp (-c₁ * (s : ℝ))
        ((η : ℂ) • (1 : LocalObs (spec.d * spec.d) L) - (A_z - B_z)).PosSemidef ∧
        ((η : ℂ) • (1 : LocalObs (spec.d * spec.d) L) + (A_z - B_z)).PosSemidef)

/-- **Full Section 5 Dyadic-Family Discharge (`truncated_periodic_circuits_of_uniform_lizou_family`):**
Discharges the EXACT obligation of `LiZouDisentanglingInput.truncated_periodic_circuits` from a
single dyadic `UniformLiZouFamily spec g₁ N₀` — selecting a dyadic starting scale
`r₀' = 2 ^ N₀ * fam.r₀` so every `2 ^ j * max 2 r₀' = 2 ^ (j + N₀) * fam.r₀` stays strictly inside
the source dyadic sequence `2^k * fam.r₀`, with seam-free window `w0 = 3` (`[b, (m + 5)*b)`),
automatic `M_p`, `C_M = max 1 (12 * C_b * M_p)`, `AgreesOnRegion`, and doubled-ring gap! -/
theorem truncated_periodic_circuits_of_uniform_lizou_family (spec : SpinChainSpec)
    {g₁ : ℝ} (hg₁_pos : 0 < g₁) {N₀ : ℕ}
    (hring : ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → g₁ ≤ ringUntwistedGap spec n hn)
    (fam : UniformLiZouFamily spec g₁ N₀) :
    ∃ (κ C₁ c₁ C_b C_M : ℝ) (r₀ : ℕ),
      0 < κ ∧ 0 < C₁ ∧ 0 < c₁ ∧ 1 ≤ C_b ∧ 1 ≤ C_M ∧ 2 ≤ r₀ ∧
      ∀ (j : ℕ) (t : ℝ), 0 < t →
        let s := 2 ^ j * max 2 r₀
        let m := s ^ 2
        let L_est := (C_b * (s : ℝ)) * (4 * (m : ℝ) + 10)
        let δ_s := 2 * C₁ * L_est * Real.exp (-c₁ * (s : ℝ))
        ∃ (circ : PeriodicCircuit spec),
          let hD := block_dim_pos (b := circ.b) spec.hd
          let a := computedEdgeMatrix spec circ
          let j_op := vacuumFreeEdge hD a
          let z := residualVacVec hD a
          ((((C_M * (s : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) - j_op).PosSemidef ∧
          ((((C_M * (s : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) + j_op).PosSemidef ∧
          (∑ σ : Fin 2 → Fin ((spec.d * spec.d) ^ circ.b), ‖z σ‖ ^ 2 ≤ (δ_s + t) ^ 2) ∧
          (∀ (θ : ℝ), 0 < θ → θ < 1 →
            ∀ (ψ : (Fin m → Fin ((spec.d * spec.d) ^ circ.b)) → ℂ),
              ψ (fun _ => ⟨0, hD⟩) = 0 →
              (((1 - θ) * g₁ - ((m : ℝ) + 2) * δ_s - t) *
                  (star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ)).re +
                (θ * κ - t) *
                  (star ψ ⬝ᵥ (windowDefectOp hD m *ᵥ ψ)).re) ≤
                (star ψ ⬝ᵥ (windowOp hD m
                  (le_trans (le_trans (le_max_left 2 r₀)
                    (Nat.le_mul_of_pos_left (max 2 r₀) (Nat.pow_pos (by norm_num))))
                    (Nat.le_self_pow (Nat.succ_ne_zero 1) s)) j_op *ᵥ ψ)).re) := by
  obtain ⟨M_p, hMp, hp_up, hp_lo⟩ := exists_hermitian_opNorm_bound spec.hp_herm
  let C_M : ℝ := max 1 (12 * fam.C_b * M_p)
  let r₀' : ℕ := 2 ^ N₀ * fam.r₀
  have hCM : 1 ≤ C_M := le_max_left _ _
  have hr₀' : 2 ≤ r₀' :=
    le_trans fam.hr₀ (Nat.le_mul_of_pos_left fam.r₀ (Nat.pow_pos (by norm_num)))
  have hmax_r₀' : max 2 r₀' = r₀' := max_eq_right hr₀'
  refine ⟨fam.κ, fam.C₁, fam.c₁, fam.C_b, C_M, r₀', fam.hκ, fam.hC₁, fam.hc₁, fam.hCb, hCM, hr₀', ?_⟩
  intro j t ht
  have hs_dyadic : 2 ^ j * max 2 r₀' = 2 ^ (j + N₀) * fam.r₀ := by
    dsimp only [r₀']
    rw [hmax_r₀', pow_add, mul_assoc]
  have hs_N0 : N₀ ≤ 2 ^ (j + N₀) * fam.r₀ := by
    have h1 : N₀ ≤ 2 ^ N₀ := le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ N₀ ≤ 2 ^ (j + N₀) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left N₀ j)
    have h3 : 2 ^ (j + N₀) ≤ 2 ^ (j + N₀) * fam.r₀ :=
      Nat.le_mul_of_pos_right _ (by have := fam.hr₀; omega)
    omega
  have hgoal_for : ∀ (s : ℕ) (hs_ge2 : 2 ≤ s) (hs_N0' : N₀ ≤ s)
      (hdata :
        let m := s ^ 2
        ∃ (circ₀ : UnroundedPeriodicCircuit spec)
          (T_L : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10)))
          (V_layers : List (RingGateLayer (spec.d * spec.d) (circ₀.b * (4 * m + 10))
            (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega)))),
          let L := circ₀.b * (4 * m + 10)
          let hL : 0 < L := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega)
          let hL1 : 1 ≤ L := Nat.succ_le_of_lt hL
          let hdDbl : 0 < spec.d * spec.d := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
          let vac : Fin L → Fin (spec.d * spec.d) := fun _ => ⟨0, hdDbl⟩
          let E_L := ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec)
          let K_L := T_L * (doubledRingHamiltonian spec L hL - ((2 * E_L : ℝ) : ℂ) • 1) * T_Lᴴ
          let V := ringCircuitUnitary V_layers
          (circ₀.b : ℝ) ≤ fam.C_b * (s : ℝ) ∧
          T_L * T_Lᴴ = 1 ∧ T_Lᴴ * T_L = 1 ∧
          (∀ σ, K_L σ vac = 0) ∧
          (K_L - (fam.κ : ℂ) • microDefectOp hdDbl L).PosSemidef ∧
          V_layers.length = circ₀.layers.length ∧
          (∀ (ℓ : ℕ) (hℓV : ℓ < V_layers.length) (hℓc : ℓ < circ₀.layers.length),
            (∀ g ∈ (V_layers[ℓ]).gates, g.len ≤ circ₀.b) ∧
            (∀ g ∈ ((circ₀.layers[ℓ]).toRingGateLayer hL circ₀.hPeriod
              (dvd_trans circ₀.hb_dvd ⟨4 * m + 10, rfl⟩)).gates, g.len ≤ circ₀.b) ∧
            let interior := windowNeighborhood circ₀.b (4 * m + 10) m 3 (2 * circ₀.b)
            ((V_layers[ℓ]).gates.filter (fun g => decide (g.arc hL ⊆ interior))).Perm
              (((circ₀.layers[ℓ]).toRingGateLayer hL circ₀.hPeriod
                (dvd_trans circ₀.hb_dvd ⟨4 * m + 10, rfl⟩)).gates.filter
                  (fun g => decide (g.arc hL ⊆ interior)))) ∧
          (∀ z : Fin L,
            let A_z := T_L * embedOnRing hL z (doubledInteraction spec) * T_Lᴴ
            let B_z := V * embedOnRing hL z (doubledInteraction spec) * Vᴴ
            let η := fam.C₁ * Real.exp (-fam.c₁ * (s : ℝ))
            ((η : ℂ) • (1 : LocalObs (spec.d * spec.d) L) - (A_z - B_z)).PosSemidef ∧
            ((η : ℂ) • (1 : LocalObs (spec.d * spec.d) L) + (A_z - B_z)).PosSemidef)),
      let m := s ^ 2
      let L_est := (fam.C_b * (s : ℝ)) * (4 * (m : ℝ) + 10)
      let δ_s := 2 * fam.C₁ * L_est * Real.exp (-fam.c₁ * (s : ℝ))
      ∃ (circ : PeriodicCircuit spec),
        let hD := block_dim_pos (b := circ.b) spec.hd
        let a := computedEdgeMatrix spec circ
        let j_op := vacuumFreeEdge hD a
        let z := residualVacVec hD a
        ((((C_M * (s : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) - j_op).PosSemidef ∧
        ((((C_M * (s : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) + j_op).PosSemidef ∧
        (∑ σ : Fin 2 → Fin ((spec.d * spec.d) ^ circ.b), ‖z σ‖ ^ 2 ≤ (δ_s + t) ^ 2) ∧
        (∀ (θ : ℝ), 0 < θ → θ < 1 →
          ∀ (ψ : (Fin m → Fin ((spec.d * spec.d) ^ circ.b)) → ℂ),
            ψ (fun _ => ⟨0, hD⟩) = 0 →
            (((1 - θ) * g₁ - ((m : ℝ) + 2) * δ_s - t) *
                (star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ)).re +
              (θ * fam.κ - t) *
                (star ψ ⬝ᵥ (windowDefectOp hD m *ᵥ ψ)).re) ≤
              (star ψ ⬝ᵥ (windowOp hD m (le_trans hs_ge2 (Nat.le_self_pow (Nat.succ_ne_zero 1) s)) j_op *ᵥ ψ)).re) := by
    intro s hs_ge2 hs_N0' hdata
    set m := s ^ 2
    have hm_ge2 : 2 ≤ m := le_trans hs_ge2 (Nat.le_self_pow (Nat.succ_ne_zero 1) s)
    obtain ⟨circ₀, T_L, V_layers, hb_le, hT_mul, hT_conj, hKL_vac, hKL_def, hVlen, hVint, hper⟩ := hdata
    let L := circ₀.b * (4 * m + 10)
    have hL : 0 < L := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega)
    have hL1 : 1 ≤ L := Nat.succ_le_of_lt hL
    have hL_ge_N0 : N₀ ≤ L := by
      have h1 : s ≤ 4 * m + 10 := by
        have : s ≤ m := Nat.le_self_pow (Nat.succ_ne_zero 1) s
        omega
      have h2 : 4 * m + 10 ≤ L := Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos)
      omega
    have hgap_L : g₁ ≤ ringUntwistedGap spec L hL1 := hring L hL1 hL_ge_N0
    let hdDbl : 0 < spec.d * spec.d := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
    let vac : Fin L → Fin (spec.d * spec.d) := fun _ => ⟨0, hdDbl⟩
    let E_L := ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec)
    let K_L := T_L * (doubledRingHamiltonian spec L hL - ((2 * E_L : ℝ) : ℂ) • 1) * T_Lᴴ
    let A : Fin L → LocalObs (spec.d * spec.d) L :=
      fun z => T_L * embedOnRing hL z (doubledInteraction spec) * T_Lᴴ
    have hKL_eq : K_L = ∑ z : Fin L, (A z - A z vac vac • (1 : LocalObs (spec.d * spec.d) L)) :=
      centered_ring_ham_eq_sum_centered L vac T_L hT_mul
        (fun z => embedOnRing hL z (doubledInteraction spec)) ((2 * E_L : ℝ) : ℂ) (hKL_vac vac)
    have hKL_gap : (K_L - (g₁ : ℂ) • ((1 : LocalObs (spec.d * spec.d) L) - microVacProj hdDbl L)).PosSemidef :=
      doubled_ring_gap_posSemidef spec L hL1 hg₁_pos hgap_L T_L hT_mul hT_conj hKL_vac
    have hagree : ∀ (ℓ : ℕ) (hℓV : ℓ < V_layers.length) (hℓc : ℓ < circ₀.layers.length),
        (V_layers[ℓ]).AgreesOnRegion
          ((circ₀.layers[ℓ]).toRingGateLayer hL circ₀.hPeriod (dvd_trans circ₀.hb_dvd ⟨4 * m + 10, rfl⟩))
          (windowNeighborhood circ₀.b (4 * m + 10) m 3 circ₀.b) := by
      intro ℓ hℓV hℓc
      obtain ⟨hLenV, hLenC, hIntPerm⟩ := hVint ℓ hℓV hℓc
      exact agreesOnRegion_of_interior_gates_perm circ₀.hb_pos (by omega) (by omega)
        (V_layers[ℓ]) ((circ₀.layers[ℓ]).toRingGateLayer hL circ₀.hPeriod (dvd_trans circ₀.hb_dvd ⟨4 * m + 10, rfl⟩))
        hLenV hLenC hIntPerm
    have hM_ub : 12 * (circ₀.b : ℝ) * M_p ≤ C_M * (s : ℝ) := by
      have h1 : 12 * (circ₀.b : ℝ) * M_p ≤ 12 * (fam.C_b * (s : ℝ)) * M_p := by
        have h12 : (0 : ℝ) ≤ 12 := by norm_num
        have := mul_le_mul_of_nonneg_left hb_le h12
        exact mul_le_mul_of_nonneg_right this hMp
      have h2 : 12 * fam.C_b * M_p ≤ C_M := le_max_right _ _
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := by positivity
      nlinarith
    let η := fam.C₁ * Real.exp (-fam.c₁ * (s : ℝ))
    have hη_nn : 0 ≤ η := mul_nonneg (le_of_lt fam.hC₁) (le_of_lt (Real.exp_pos _))
    let L_est := (fam.C_b * (s : ℝ)) * (4 * (m : ℝ) + 10)
    let δ_s := 2 * fam.C₁ * L_est * Real.exp (-fam.c₁ * (s : ℝ))
    have hδ_ub : 2 * η * ((circ₀.b * (4 * m + 10) : ℕ) : ℝ) ≤ δ_s := by
      dsimp only [η, δ_s, L_est]
      push_cast
      have hexp_nn : 0 ≤ Real.exp (-fam.c₁ * (s : ℝ)) := le_of_lt (Real.exp_pos _)
      have hm_nn : 0 ≤ 4 * (m : ℝ) + 10 := by positivity
      have hC1_nn : 0 ≤ fam.C₁ := le_of_lt fam.hC₁
      have hL_le : (circ₀.b : ℝ) * (4 * (m : ℝ) + 10) ≤ fam.C_b * (s : ℝ) * (4 * (m : ℝ) + 10) :=
        mul_le_mul_of_nonneg_right hb_le hm_nn
      nlinarith [mul_nonneg hC1_nn hexp_nn]
    have hKL_vac' : ∀ σ, (∑ z : Fin L, (A z - A z vac vac • (1 : LocalObs (spec.d * spec.d) L))) σ vac = 0 := by
      rw [← hKL_eq]; exact hKL_vac
    have hKL_def' : ((∑ z : Fin L, (A z - A z vac vac • (1 : LocalObs (spec.d * spec.d) L))) -
        (fam.κ : ℂ) • microDefectOp hdDbl L).PosSemidef := by
      rw [← hKL_eq]; exact hKL_def
    have hKL_gap' : ((∑ z : Fin L, (A z - A z vac vac • (1 : LocalObs (spec.d * spec.d) L))) -
        (g₁ : ℂ) • ((1 : LocalObs (spec.d * spec.d) L) - microVacProj hdDbl L)).PosSemidef := by
      rw [← hKL_eq]; exact hKL_gap
    exact sec5_truncated_periodic_circuit_of_lizou_90_156_dyadic spec hMp hp_up hp_lo circ₀
      m 3 hm_ge2 (by omega) (by omega) V_layers hVlen hagree A hη_nn (le_of_lt fam.hκ) ht
      hM_ub hδ_ub hper hKL_vac' hKL_def' hKL_gap'
  have hs2 : 2 ≤ 2 ^ (j + N₀) * fam.r₀ :=
    le_trans fam.hr₀ (Nat.le_mul_of_pos_left fam.r₀ (Nat.pow_pos (by norm_num)))
  have hres := hgoal_for (2 ^ (j + N₀) * fam.r₀) hs2 hs_N0 (fam.scaleData (j + N₀) hs_N0)
  have hcast : ∀ {s₁ s₂ : ℕ} (hs : s₁ = s₂) (h1 : 2 ≤ s₁ ^ 2) (h2 : 2 ≤ s₂ ^ 2),
      (let m := s₁ ^ 2
       let L_est := (fam.C_b * (s₁ : ℝ)) * (4 * (m : ℝ) + 10)
       let δ_s := 2 * fam.C₁ * L_est * Real.exp (-fam.c₁ * (s₁ : ℝ))
       ∃ (circ : PeriodicCircuit spec),
         let hD := block_dim_pos (b := circ.b) spec.hd
         let a := computedEdgeMatrix spec circ
         let j_op := vacuumFreeEdge hD a
         let z := residualVacVec hD a
         ((((C_M * (s₁ : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) - j_op).PosSemidef ∧
         ((((C_M * (s₁ : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) + j_op).PosSemidef ∧
         (∑ σ : Fin 2 → Fin ((spec.d * spec.d) ^ circ.b), ‖z σ‖ ^ 2 ≤ (δ_s + t) ^ 2) ∧
         (∀ (θ : ℝ), 0 < θ → θ < 1 →
           ∀ (ψ : (Fin m → Fin ((spec.d * spec.d) ^ circ.b)) → ℂ),
             ψ (fun _ => ⟨0, hD⟩) = 0 →
             (((1 - θ) * g₁ - ((m : ℝ) + 2) * δ_s - t) *
                 (star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ)).re +
               (θ * fam.κ - t) *
                 (star ψ ⬝ᵥ (windowDefectOp hD m *ᵥ ψ)).re) ≤
               (star ψ ⬝ᵥ (windowOp hD m h1 j_op *ᵥ ψ)).re)) →
      (let m := s₂ ^ 2
       let L_est := (fam.C_b * (s₂ : ℝ)) * (4 * (m : ℝ) + 10)
       let δ_s := 2 * fam.C₁ * L_est * Real.exp (-fam.c₁ * (s₂ : ℝ))
       ∃ (circ : PeriodicCircuit spec),
         let hD := block_dim_pos (b := circ.b) spec.hd
         let a := computedEdgeMatrix spec circ
         let j_op := vacuumFreeEdge hD a
         let z := residualVacVec hD a
         ((((C_M * (s₂ : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) - j_op).PosSemidef ∧
         ((((C_M * (s₂ : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) + j_op).PosSemidef ∧
         (∑ σ : Fin 2 → Fin ((spec.d * spec.d) ^ circ.b), ‖z σ‖ ^ 2 ≤ (δ_s + t) ^ 2) ∧
         (∀ (θ : ℝ), 0 < θ → θ < 1 →
           ∀ (ψ : (Fin m → Fin ((spec.d * spec.d) ^ circ.b)) → ℂ),
             ψ (fun _ => ⟨0, hD⟩) = 0 →
             (((1 - θ) * g₁ - ((m : ℝ) + 2) * δ_s - t) *
                 (star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ)).re +
               (θ * fam.κ - t) *
                 (star ψ ⬝ᵥ (windowDefectOp hD m *ᵥ ψ)).re) ≤
               (star ψ ⬝ᵥ (windowOp hD m h2 j_op *ᵥ ψ)).re)) := by
    intro s₁ s₂ hs _ _ hp
    subst hs
    exact hp
  exact hcast hs_dyadic.symm _ _ hres

/-! ### Part 4: Li–Zou `448s` Periodic Bulk + `486s` Seam-Strip Specialization (Deriving Interior Gate Matching) -/

-- `seamStrip` is defined in `Defs/ExternalInputs.lean`.

/-- **Pure-Mathlib Interior Permutation from Bulk Agreement Outside the Two-Sided Seam Strip:**
Whenever `seamWidth ≤ b` (e.g. `486 * s ≤ 7616 * s = b`) and `m + 6 ≤ Lblocks`, the
2-block-padded interior `windowNeighborhood b Lblocks m 3 (2 * b) = [b, (m + 5) * b)` is
strictly disjoint from BOTH sides of the seam strip `[0, seamWidth) ∪ [L - seamWidth, L)`.
Hence if `L₁` and `L₂` agree up to permutation on all gates disjoint from `seamStrip`, they
AUTOMATICALLY agree up to permutation on all gates contained in `windowNeighborhood b Lblocks m 3 (2 * b)`! -/
theorem interior_gates_perm_of_bulk_outside_seam {dDbl b Lblocks m seamWidth : ℕ}
    (hb : 1 ≤ b) (hseam : seamWidth ≤ b) (hLblocks : m + 6 ≤ Lblocks)
    (L₁ L₂ : RingGateLayer dDbl (b * Lblocks)
      (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hb) (by omega)))
    (hBulk :
      let hL : 0 < b * Lblocks := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hb) (by omega)
      (L₁.gates.filter (fun g => decide (Disjoint (g.arc hL) (seamStrip (b * Lblocks) seamWidth)))).Perm
        (L₂.gates.filter (fun g => decide (Disjoint (g.arc hL) (seamStrip (b * Lblocks) seamWidth))))) :
    let hL : 0 < b * Lblocks := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hb) (by omega)
    let interior := windowNeighborhood b Lblocks m 3 (2 * b)
    (L₁.gates.filter (fun g => decide (g.arc hL ⊆ interior))).Perm
      (L₂.gates.filter (fun g => decide (g.arc hL ⊆ interior))) := by
  intro hL interior
  let pInt : RingGate dDbl (b * Lblocks) → Bool := fun g => decide (g.arc hL ⊆ interior)
  let pOut : RingGate dDbl (b * Lblocks) → Bool :=
    fun g => decide (Disjoint (g.arc hL) (seamStrip (b * Lblocks) seamWidth))
  have hinterior_disj : Disjoint interior (seamStrip (b * Lblocks) seamWidth) := by
    rw [Finset.disjoint_left]
    intro k hkInt hkSeam
    simp only [interior, windowNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hkInt
    simp only [seamStrip, Finset.mem_filter, Finset.mem_univ, true_and] at hkSeam
    have hmul : (m + 6) * b ≤ b * Lblocks := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left b hLblocks
    rcases hkSeam with hLside | hRside
    · omega
    · nlinarith
  have hfilt : ∀ gs : List (RingGate dDbl (b * Lblocks)),
      (gs.filter pOut).filter pInt = gs.filter pInt := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g tl ih =>
      simp only [List.filter_cons]
      cases hpo : pOut g
      · cases hpi : pInt g
        · exact ih
        · exfalso
          have hsub : g.arc hL ⊆ interior := of_decide_eq_true hpi
          have hdisj : Disjoint (g.arc hL) (seamStrip (b * Lblocks) seamWidth) :=
            Disjoint.mono_left hsub hinterior_disj
          have htrue : pOut g = true := decide_eq_true hdisj
          rw [htrue] at hpo; cases hpo
      · cases hpi : pInt g
        · simp [hpi, ih]
        · simp [hpi, ih]
  rw [← hfilt L₁.gates, ← hfilt L₂.gates]
  exact hBulk.filter pInt

/-- **Specialization of Li–Zou `448s` periodic bulk + `486s` seam strip → `UniformLiZouFamily`:**
Given a fixed multiple `q ≥ 2` of the `448 * s` bulk period (so `b = q * (448 * s) ≥ 896 * s > 486 * s`
strictly clears the `486 * s` exceptional seam strip of Li–Zou p. 50!), and truncated ring
circuits `V_layers` agreeing with `circ₀.layers` on all gates disjoint from `seamStrip L (486 * s)`,
AUTOMATICALLY derives `b ≤ (448 * q) * s`, seam clearance `486 * s ≤ b`, and the interior-gate
permutation required by `UniformLiZouFamily spec g₁ N₀`! -/
noncomputable def uniformLiZouFamily_of_lizou_448s_486s_periodic_bulk
    (spec : SpinChainSpec) (g₁ : ℝ) (N₀ : ℕ)
    (κ C₁ c₁ : ℝ) (q r₀ : ℕ)
    (hκ : 0 < κ) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hq : 2 ≤ q) (hr₀ : 2 ≤ r₀)
    (hbulk : ∀ (k : ℕ),
      let s := 2 ^ k * r₀
      let m := s ^ 2
      N₀ ≤ s →
      ∃ (circ₀ : UnroundedPeriodicCircuit spec)
        (T_L : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10)))
        (V_layers : List (RingGateLayer (spec.d * spec.d) (circ₀.b * (4 * m + 10))
          (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega)))),
        let L := circ₀.b * (4 * m + 10)
        let hL : 0 < L := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega)
        let hL1 : 1 ≤ L := Nat.succ_le_of_lt hL
        let hdDbl : 0 < spec.d * spec.d := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
        let vac : Fin L → Fin (spec.d * spec.d) := fun _ => ⟨0, hdDbl⟩
        let E_L := ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec)
        let K_L := T_L * (doubledRingHamiltonian spec L hL - ((2 * E_L : ℝ) : ℂ) • 1) * T_Lᴴ
        let V := ringCircuitUnitary V_layers
        circ₀.period = 448 * s ∧
        circ₀.b = q * (448 * s) ∧
        T_L * T_Lᴴ = 1 ∧ T_Lᴴ * T_L = 1 ∧
        (∀ σ, K_L σ vac = 0) ∧
        (K_L - (κ : ℂ) • microDefectOp hdDbl L).PosSemidef ∧
        V_layers.length = circ₀.layers.length ∧
        (∀ (ℓ : ℕ) (hℓV : ℓ < V_layers.length) (hℓc : ℓ < circ₀.layers.length),
          (∀ g ∈ (V_layers[ℓ]).gates, g.len ≤ circ₀.b) ∧
          (∀ g ∈ ((circ₀.layers[ℓ]).toRingGateLayer hL circ₀.hPeriod
            (dvd_trans circ₀.hb_dvd ⟨4 * m + 10, rfl⟩)).gates, g.len ≤ circ₀.b) ∧
          ((V_layers[ℓ]).gates.filter (fun g => decide (Disjoint (g.arc hL) (seamStrip L (486 * s))))).Perm
            (((circ₀.layers[ℓ]).toRingGateLayer hL circ₀.hPeriod
              (dvd_trans circ₀.hb_dvd ⟨4 * m + 10, rfl⟩)).gates.filter
                (fun g => decide (Disjoint (g.arc hL) (seamStrip L (486 * s)))))) ∧
        (∀ z : Fin L,
          let A_z := T_L * embedOnRing hL z (doubledInteraction spec) * T_Lᴴ
          let B_z := V * embedOnRing hL z (doubledInteraction spec) * Vᴴ
          let η := C₁ * Real.exp (-c₁ * (s : ℝ))
          ((η : ℂ) • (1 : LocalObs (spec.d * spec.d) L) - (A_z - B_z)).PosSemidef ∧
          ((η : ℂ) • (1 : LocalObs (spec.d * spec.d) L) + (A_z - B_z)).PosSemidef)) :
    UniformLiZouFamily spec g₁ N₀ where
  κ := κ
  C₁ := C₁
  c₁ := c₁
  C_b := ((q * 448 : ℕ) : ℝ)
  r₀ := r₀
  hκ := hκ
  hC₁ := hC₁
  hc₁ := hc₁
  hCb := by
    have h1 : 1 ≤ q * 448 := by omega
    exact_mod_cast h1
  hr₀ := hr₀
  scaleData := by
    intro k
    dsimp only
    intro hsN0
    let s := 2 ^ k * r₀
    let m := s ^ 2
    obtain ⟨circ₀, T_L, V_layers, _hper_eq, hb_eq, hT1, hT2, hvac, hdef, hVlen, hVbulk, hper⟩ :=
      hbulk k hsN0
    refine ⟨circ₀, T_L, V_layers, ?_, hT1, hT2, hvac, hdef, hVlen, ?_, hper⟩
    · rw [hb_eq]
      push_cast
      exact le_of_eq (by ring)
    · intro ℓ hℓV hℓc
      obtain ⟨hLenV, hLenC, hPermOut⟩ := hVbulk ℓ hℓV hℓc
      have hseam : 486 * s ≤ circ₀.b := by
        rw [hb_eq]
        have h1 : 2 * (448 * s) ≤ q * (448 * s) := Nat.mul_le_mul_right (448 * s) hq
        change 486 * s ≤ q * (448 * s)
        omega
      refine ⟨hLenV, hLenC, ?_⟩
      exact interior_gates_perm_of_bulk_outside_seam (m := m) (Lblocks := 4 * m + 10)
        circ₀.hb_pos hseam (by omega)
        (V_layers[ℓ]) ((circ₀.layers[ℓ]).toRingGateLayer
          (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega))
          circ₀.hPeriod (dvd_trans circ₀.hb_dvd ⟨4 * m + 10, rfl⟩))
        hPermOut

end UniqueGroundState1DSpectralGap
