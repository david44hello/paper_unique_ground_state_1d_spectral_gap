-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.JoinRing
public import UniqueGroundState1DSpectralGap.Joining.SiteMap
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_UCPAdmissibility

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Moving an operator away from the twist -/

namespace Sandwich2

theorem quadForm_eq_sum_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

theorem vecNorm_sq_eq_sum_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  exact (vecNorm_sq v).trans
    (congrArg Complex.re (quadForm_eq_sum_norm_sq v))

theorem vecNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    0 ≤ vecNorm v := by
  exact norm_nonneg _

theorem vecNorm_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    vecNorm (Pi.single i (1 : ℂ)) = 1 := by
  have hs : vecNorm (Pi.single i (1 : ℂ)) ^ 2 = 1 := by
    rw [vecNorm_sq_eq_sum_norm_sq]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_apply, hji, Ne.symm hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hn := vecNorm_nonneg (Pi.single i (1 : ℂ))
  nlinarith

theorem norm_apply_le_vecNorm {ι : Type*} [Fintype ι] (v : ι → ℂ) (i : ι) :
    ‖v i‖ ≤ vecNorm v := by
  classical
  have hs : ‖v i‖ ^ 2 ≤ vecNorm v ^ 2 := by
    rw [vecNorm_sq_eq_sum_norm_sq]
    exact Finset.single_le_sum
      (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i)
  have hn := vecNorm_nonneg v
  have hi := norm_nonneg (v i)
  nlinarith

theorem entry_norm_le_of_mulVec_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {b : ℝ}
    (hM : ∀ v, vecNorm (M *ᵥ v) ≤ b * vecNorm v) (i j : ι) :
    ‖M i j‖ ≤ b := by
  have hentry : (M *ᵥ Pi.single j (1 : ℂ)) i = M i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  calc
    ‖M i j‖ = ‖(M *ᵥ Pi.single j (1 : ℂ)) i‖ := by rw [hentry]
    _ ≤ vecNorm (M *ᵥ Pi.single j (1 : ℂ)) :=
      norm_apply_le_vecNorm _ _
    _ ≤ b * vecNorm (Pi.single j (1 : ℂ)) := hM _
    _ = b := by rw [vecNorm_single, mul_one]

theorem mul_mulVec {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    (A * B) *ᵥ v = A *ᵥ (B *ᵥ v) := by
  classical
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

theorem quadForm_mulVec {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) =
      star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) := by
  classical
  have hadj (w : ι → ℂ) :
      star (A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Aᴴ *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [mul_mulVec]
  exact hadj (A *ᵥ v)

theorem vecNorm_mulVec_of_conjTranspose_mul {ι : Type*}
    [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) (v : ι → ℂ) :
    vecNorm (U *ᵥ v) = vecNorm v := by
  have hs : vecNorm (U *ᵥ v) ^ 2 = vecNorm v ^ 2 := by
    calc
      vecNorm (U *ᵥ v) ^ 2 =
          (star (U *ᵥ v) ⬝ᵥ (U *ᵥ v)).re := vecNorm_sq _
      _ = (star v ⬝ᵥ v).re := by
        rw [quadForm_mulVec, hU, Matrix.one_mulVec]
      _ = vecNorm v ^ 2 := (vecNorm_sq v).symm
  have hn₁ := vecNorm_nonneg (U *ᵥ v)
  have hn₂ := vecNorm_nonneg v
  nlinarith

theorem unitary_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (k : ℕ) :
    U ^ k * (U ^ k)ᴴ = 1 ∧ (U ^ k)ᴴ * U ^ k = 1 := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      simp only [pow_succ, Matrix.conjTranspose_mul]
      constructor
      · calc
          U ^ k * U * (Uᴴ * (U ^ k)ᴴ) =
              U ^ k * (U * Uᴴ) * (U ^ k)ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hU₁, Matrix.mul_one, ih.1]
      · calc
          (Uᴴ * (U ^ k)ᴴ) * (U ^ k * U) =
              Uᴴ * ((U ^ k)ᴴ * U ^ k) * U := by
                simp only [Matrix.mul_assoc]
          _ = 1 := by rw [ih.2, Matrix.mul_one, hU₂]

theorem conjugate_mulVec_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1)
    (W : Matrix ι ι ℂ) {b : ℝ}
    (hW : ∀ v, vecNorm (W *ᵥ v) ≤ b * vecNorm v) (v : ι → ℂ) :
    vecNorm ((U * W * Uᴴ) *ᵥ v) ≤ b * vecNorm v := by
  have hUstar : (Uᴴ)ᴴ * Uᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hU₁
  calc
    vecNorm ((U * W * Uᴴ) *ᵥ v) =
        vecNorm (W *ᵥ (Uᴴ *ᵥ v)) := by
          rw [mul_mulVec, mul_mulVec,
            vecNorm_mulVec_of_conjTranspose_mul hU₂]
    _ ≤ b * vecNorm (Uᴴ *ᵥ v) := hW _
    _ = b * vecNorm v := by
      rw [vecNorm_mulVec_of_conjTranspose_mul hUstar]

/-- Every entry of a window matrix occurs as an entry of its embedding. -/
theorem window_entry_norm_le {d len N : ℕ} (hd : 0 < d)
    (off : ℕ) (hbound : off + len ≤ N) (Z : LocalObs d len) {b : ℝ}
    (hZ : ∀ σ τ, ‖embedRingWindow off hbound Z σ τ‖ ≤ b) :
    ∀ σ τ, ‖Z σ τ‖ ≤ b := by
  classical
  let extend : (Fin len → Fin d) → (Fin N → Fin d) := fun c k =>
    if hk : off ≤ k.val ∧ k.val < off + len then
      c ⟨k.val - off, by omega⟩
    else
      ⟨0, hd⟩
  have hext (c : Fin len → Fin d) :
      (fun j : Fin len => extend c ⟨off + j.val, by omega⟩) = c := by
    funext j
    have hj : off ≤ off + j.val ∧ off + j.val < off + len := by
      have := j.isLt
      omega
    dsimp only [extend]
    rw [dif_pos hj]
    apply congrArg c
    apply Fin.ext
    change off + j.val - off = j.val
    omega
  intro σ τ
  have hout : ∀ k : Fin N,
      (k.val < off ∨ off + len ≤ k.val) → extend σ k = extend τ k := by
    intro k hk
    have hk' : ¬ (off ≤ k.val ∧ k.val < off + len) := by omega
    simp only [extend, dif_neg hk']
  have hentry :
      embedRingWindow off hbound Z (extend σ) (extend τ) = Z σ τ := by
    simp only [embedRingWindow, if_pos hout]
    rw [hext σ, hext τ]
  simpa only [hentry] using hZ (extend σ) (extend τ)

/-- An operator acts only on `S` when it is placed along the inclusion of `S`. -/
def SiteSupported {d : ℕ} {V : Type*} (S : Set V)
    (M : Matrix (V → Fin d) (V → Fin d) ℂ) : Prop :=
  ∃ A : Matrix (S → Fin d) (S → Fin d) ℂ,
    M = siteOp (Subtype.val : S → V) A

theorem siteSupported_siteOp {d : ℕ} {U V : Type*}
    (S : Set V) (f : U → V) (hf : ∀ u, f u ∈ S)
    (A : Matrix (U → Fin d) (U → Fin d) ℂ) :
    SiteSupported S (siteOp f A) := by
  let f' : U → S := fun u => ⟨f u, hf u⟩
  refine ⟨siteOp f' A, ?_⟩
  symm
  exact siteOp_comp f' Subtype.val_injective A

theorem siteSupported_mono {d : ℕ} {V : Type*} {S R : Set V}
    (hsub : S ⊆ R) {M : Matrix (V → Fin d) (V → Fin d) ℂ}
    (hM : SiteSupported S M) : SiteSupported R M := by
  rcases hM with ⟨A, rfl⟩
  exact siteSupported_siteOp R Subtype.val (fun x => hsub x.property) A

theorem siteSupported_conjTranspose {d : ℕ} {V : Type*} {S : Set V}
    {M : Matrix (V → Fin d) (V → Fin d) ℂ}
    (hM : SiteSupported S M) : SiteSupported S Mᴴ := by
  rcases hM with ⟨A, rfl⟩
  exact ⟨Aᴴ, siteOp_conjTranspose Subtype.val A⟩

theorem siteSupported_mul {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {S : Set V} {M L : Matrix (V → Fin d) (V → Fin d) ℂ}
    (hM : SiteSupported S M) (hL : SiteSupported S L) :
    SiteSupported S (M * L) := by
  classical
  rcases hM with ⟨A, rfl⟩
  rcases hL with ⟨B, rfl⟩
  exact ⟨A * B, (siteOp_mul Subtype.val_injective A B).symm⟩

theorem siteSupported_comm {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {S R : Set V} {M L : Matrix (V → Fin d) (V → Fin d) ℂ}
    (hdisj : Disjoint S R) (hM : SiteSupported S M) (hL : SiteSupported R L) :
    M * L = L * M := by
  classical
  rcases hM with ⟨A, rfl⟩
  rcases hL with ⟨B, rfl⟩
  have hd :
      Disjoint (Set.range (Subtype.val : S → V))
        (Set.range (Subtype.val : R → V)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with ⟨s, hs⟩
    rcases hy with ⟨r, hr⟩
    exact Set.disjoint_left.mp hdisj (hs ▸ s.property) (hr ▸ r.property)
  exact siteOp_comm Subtype.val_injective Subtype.val_injective hd A B

/-- Conjugation by a one-site unitary preserves every support set. -/
theorem siteSupported_singleton_conj {d : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] {S : Set V} {z : V}
    {U M : Matrix (V → Fin d) (V → Fin d) ℂ}
    (hU : SiteSupported ({z} : Set V) U) (hunit : U * Uᴴ = 1)
    (hM : SiteSupported S M) :
    SiteSupported S (U * M * Uᴴ) := by
  classical
  by_cases hz : z ∈ S
  · have hUS : SiteSupported S U := by
      apply siteSupported_mono (M := U) ?_ hU
      intro x hx
      have hxz : x = z := Set.mem_singleton_iff.mp hx
      subst x
      exact hz
    exact siteSupported_mul (siteSupported_mul hUS hM)
      (siteSupported_conjTranspose hUS)
  · have hd : Disjoint S ({z} : Set V) := by
      apply Set.disjoint_left.mpr
      intro x hx hxz
      have heq : x = z := Set.mem_singleton_iff.mp hxz
      exact hz (heq ▸ hx)
    have hc : M * U = U * M := siteSupported_comm hd hM hU
    have heq : U * M * Uᴴ = M := by
      rw [← hc, Matrix.mul_assoc, hunit, Matrix.mul_one]
    rw [heq]
    exact hM

theorem siteSupported_perm {d : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (π : Equiv.Perm V)
    {S R : Set V} {M : Matrix (V → Fin d) (V → Fin d) ℂ}
    (hM : SiteSupported S M) (hmove : ∀ x, x ∈ S → π x ∈ R) :
    SiteSupported R (sitePerm d π * M * (sitePerm d π)ᴴ) := by
  classical
  rcases hM with ⟨A, rfl⟩
  rw [sitePerm_conj]
  exact siteSupported_siteOp R (π ∘ Subtype.val)
    (fun x => hmove x.val x.property) A

/-- Support on an ordinary interval gives a window embedding. -/
theorem siteSupported_window {d len N : ℕ}
    (off : ℕ) (hbound : off + len ≤ N) (M : LocalObs d N)
    (hM : SiteSupported
      {x : Fin N | off ≤ x.val ∧ x.val < off + len} M) :
    ∃ Z : LocalObs d len, M = embedRingWindow off hbound Z := by
  classical
  rcases hM with ⟨A, rfl⟩
  change
    ({x : Fin N // off ≤ x.val ∧ x.val < off + len} → Fin d) →
      ({x : Fin N // off ≤ x.val ∧ x.val < off + len} → Fin d) → ℂ at A
  let restrict (c : Fin len → Fin d) :
      {x : Fin N // off ≤ x.val ∧ x.val < off + len} → Fin d :=
    fun x => c ⟨x.val.val - off, by
      have hx : off ≤ x.val.val ∧ x.val.val < off + len := x.property
      omega⟩
  refine ⟨fun σ τ => A (restrict σ) (restrict τ), ?_⟩
  ext σ τ
  have hcond :
      (∀ k : Fin N,
        k ∉ Set.range
          (Subtype.val :
            {x : Fin N // off ≤ x.val ∧ x.val < off + len} → Fin N) →
          σ k = τ k) ↔
        (∀ k : Fin N, (k.val < off ∨ off + len ≤ k.val) → σ k = τ k) := by
    constructor
    · intro h k hk
      apply h k
      rintro ⟨x, hx⟩
      have hp : off ≤ x.val.val ∧ x.val.val < off + len := x.property
      have heq : x.val.val = k.val := congrArg Fin.val hx
      omega
    · intro h k hk
      apply h k
      by_contra hnot
      apply hk
      refine ⟨⟨k, ?_⟩, rfl⟩
      change off ≤ k.val ∧ k.val < off + len
      omega
  have hrestrict (c : Fin N → Fin d) :
      restrict (fun j : Fin len => c ⟨off + j.val, by omega⟩) =
        c ∘ Subtype.val := by
    funext x
    dsimp only [restrict, Function.comp_def]
    apply congrArg c
    apply Fin.ext
    change off + (x.val.val - off) = x.val.val
    have hx : off ≤ x.val.val ∧ x.val.val < off + len := x.property
    omega
  symm
  refine Joinring.ite_eq_siteOp hcond.symm ?_
  exact congrArg₂ A (hrestrict σ) (hrestrict τ)

/-- The successor permutation of the sites of a nonempty ring. -/
def shiftSites {N : ℕ} (hN : 0 < N) : Equiv.Perm (Fin N) where
  toFun k := ⟨(k.val + 1) % N, Nat.mod_lt _ hN⟩
  invFun k := ⟨(k.val + N - 1) % N, Nat.mod_lt _ hN⟩
  left_inv k := by
    apply Fin.ext
    dsimp only
    by_cases h : k.val + 1 < N
    · rw [Nat.mod_eq_of_lt h]
      have h1 : k.val + 1 + N - 1 = k.val + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    · have hk : k.val + 1 = N := by omega
      rw [hk, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
      omega
  right_inv k := by
    apply Fin.ext
    dsimp only
    by_cases h0 : k.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
      have h1 : N - 1 + 1 = N := by omega
      rw [h1, Nat.mod_self]
    · have h1 : k.val + N - 1 = (k.val - 1) + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 1 < N)]
      have h2 : k.val - 1 + 1 = k.val := by omega
      rw [h2, Nat.mod_eq_of_lt k.isLt]

theorem cyclicShiftMatrix_eq_sitePerm {d N : ℕ} (hN : 0 < N) :
    cyclicShiftMatrix (d := d) hN = sitePerm d (shiftSites hN) := by
  ext σ τ
  have hiff :
      (∀ k : Fin N, σ ⟨(k.val + 1) % N, Nat.mod_lt _ hN⟩ = τ k) ↔
        σ ∘ shiftSites hN = τ := by
    constructor
    · intro h
      funext k
      exact h k
    · intro h k
      exact congrFun h k
  simp only [cyclicShiftMatrix, sitePerm, hiff]

theorem siteZeroUnitary_siteSupported {d N : ℕ} (hN : 0 < N)
    (U : Matrix (Fin d) (Fin d) ℂ) :
    SiteSupported ({⟨0, hN⟩} : Set (Fin N)) (siteZeroUnitary hN U) := by
  classical
  let f : Unit → Fin N := fun _ => ⟨0, hN⟩
  let A : Matrix (Unit → Fin d) (Unit → Fin d) ℂ :=
    fun σ τ => U (σ ()) (τ ())
  have heq : siteZeroUnitary hN U = siteOp f A := by
    ext σ τ
    have hrange (k : Fin N) : k ∈ Set.range f ↔ k.val = 0 := by
      constructor
      · rintro ⟨u, hu⟩
        exact (congrArg Fin.val hu).symm
      · intro hk
        refine ⟨(), ?_⟩
        apply Fin.ext
        exact hk.symm
    simp only [siteZeroUnitary, siteOp, hrange]
    simpa only [A, f, Function.comp_def]
  rw [heq]
  apply siteSupported_siteOp
  intro u
  exact Set.mem_singleton_iff.mpr rfl

theorem siteZeroUnitary_mul_conjTranspose (spec : SpinChainSpec)
    (N : ℕ) (hN : 0 < N) (g : OnSiteSymmetry spec) :
    siteZeroUnitary hN g.U * (siteZeroUnitary hN g.U)ᴴ = 1 := by
  have hS :
      cyclicShiftMatrix (d := spec.d) hN *
        (cyclicShiftMatrix (d := spec.d) hN)ᴴ = 1 := by
    simpa only [cyclicShiftMatrix_eq_sitePerm] using
      (sitePerm_mul_conjTranspose (d := spec.d) (shiftSites hN))
  calc
    siteZeroUnitary hN g.U * (siteZeroUnitary hN g.U)ᴴ =
        siteZeroUnitary hN g.U *
          (cyclicShiftMatrix hN * (cyclicShiftMatrix hN)ᴴ) *
          (siteZeroUnitary hN g.U)ᴴ := by
            rw [hS, Matrix.mul_one]
    _ = twistedShiftUnitary spec N hN g *
        (twistedShiftUnitary spec N hN g)ᴴ := by
          simp only [twistedShiftUnitary, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := (twistedShiftUnitary_unitary spec N hN g).1

/-- A twisted translation moves support by one site. -/
theorem siteSupported_twistedShift (spec : SpinChainSpec)
    {N : ℕ} (hN : 0 < N) (g : OnSiteSymmetry spec)
    {S R : Set (Fin N)} {M : LocalObs spec.d N}
    (hM : SiteSupported S M)
    (hmove : ∀ x, x ∈ S → shiftSites hN x ∈ R) :
    SiteSupported R
      (twistedShiftUnitary spec N hN g * M *
        (twistedShiftUnitary spec N hN g)ᴴ) := by
  have hrot : SiteSupported R
      (cyclicShiftMatrix hN * M * (cyclicShiftMatrix hN)ᴴ) := by
    simpa only [cyclicShiftMatrix_eq_sitePerm] using
      (siteSupported_perm (shiftSites hN) hM hmove)
  have hconj := siteSupported_singleton_conj
    (siteZeroUnitary_siteSupported hN g.U)
    (siteZeroUnitary_mul_conjTranspose spec N hN g) hrot
  simpa only [twistedShiftUnitary, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    using hconj

/-- The image of a support set under a cyclic translation. -/
def shiftedSites {N : ℕ} (k : ℕ) (S : Set (Fin N)) : Set (Fin N) :=
  {x | ∃ y, y ∈ S ∧ (y.val + k) % N = x.val}

theorem siteSupported_twistedShift_pow (spec : SpinChainSpec)
    {N : ℕ} (hN : 0 < N) (g : OnSiteSymmetry spec)
    {S : Set (Fin N)} {M : LocalObs spec.d N}
    (hM : SiteSupported S M) (k : ℕ) :
    SiteSupported (shiftedSites k S)
      (twistedShiftUnitary spec N hN g ^ k * M *
        (twistedShiftUnitary spec N hN g ^ k)ᴴ) := by
  induction k with
  | zero =>
      have hbase : SiteSupported (shiftedSites 0 S) M := by
        apply siteSupported_mono (M := M) ?_ hM
        intro x hx
        exact ⟨x, hx, by simp only [Nat.add_zero, Nat.mod_eq_of_lt x.isLt]⟩
      simpa using hbase
  | succ k ih =>
      have hmove : ∀ x, x ∈ shiftedSites k S →
          shiftSites hN x ∈ shiftedSites (k + 1) S := by
        intro x hx
        rcases hx with ⟨y, hy, heq⟩
        refine ⟨y, hy, ?_⟩
        change (y.val + (k + 1)) % N = (x.val + 1) % N
        rw [← heq, ← Nat.add_assoc]
        simp only [Nat.add_mod, Nat.mod_mod]
      have hnext := siteSupported_twistedShift spec hN g ih hmove
      simpa only [pow_succ', Matrix.conjTranspose_mul, Matrix.mul_assoc] using hnext

/-- The sandwich is supported on the first ring and the two junction neighborhoods. -/
theorem sandwich_support
    (spec : SpinChainSpec) (n n' q p K K₁ K₂ : ℕ) (hn' : 0 < n')
    (hK₁ : K₁ ≤ K) (hK₂ : K₂ ≤ K)
    (hq₁ : K ≤ q) (hq₂ : q + K + 1 ≤ n) (hp₁ : K ≤ p) (hp₂ : p + K + 1 ≤ n')
    (Y₁ : TwoCopyObs spec.d (2 * K₁ + 1)) (Y₂ : TwoCopyObs spec.d (2 * K₂ + 1))
    (B : LocalObs spec.d n) (W : LocalObs spec.d (n + n'))
    (hW : onPairs q p (by omega) (by omega) W =
      embedPairWindow (q - K₁) (by omega) (p - K₁) (by omega) Y₁ *
        (B ⊗ₖ (1 : LocalObs spec.d n')) *
        onPairs q p (by omega) (by omega)
          (embedTwoWindowsRing (q - K₂) (by omega) (q + n' - K₂) (by omega) Y₂)) :
    SiteSupported
      {x : Fin (n + n') | x.val ≤ q + K ∨ q + n' - K ≤ x.val} W := by
  have hqn : q ≤ n := by omega
  have hpn : p ≤ n' := by omega
  have hmem : ∀ v : Fin n ⊕ Fin n', (∀ j, v = Sum.inr j → p - K ≤ j.val ∧ j.val ≤ p + K) →
      joinSites n n' q p hqn hpn v ∈ {x : Fin (n + n') | x.val ≤ q + K ∨ q + n' - K ≤ x.val} := by
    rintro (i | j) hv
    · change (joinSitesFun n n' q p hqn hpn (Sum.inl i)).val ≤ q + K ∨ q + n' - K ≤ (joinSitesFun n n' q p hqn hpn (Sum.inl i)).val
      unfold joinSitesFun
      by_cases h : i.val < q
      · simp only [h, if_true]
        omega
      · simp only [h, if_false]
        omega
    · have hj := hv j rfl
      change (joinSitesFun n n' q p hqn hpn (Sum.inr j)).val ≤ q + K ∨ q + n' - K ≤ (joinSitesFun n n' q p hqn hpn (Sum.inr j)).val
      unfold joinSitesFun
      by_cases h : p ≤ j.val
      · simp only [h, dite_true]
        omega
      · simp only [h, dite_false]
        omega
  have hback : ∀ {U : Type} (f : U → Fin n ⊕ Fin n') (A : Matrix (U → Fin spec.d) (U → Fin spec.d) ℂ),
      Joinring.pairOp f A = onPairs q p hqn hpn (siteOp (joinSites n n' q p hqn hpn ∘ f) A) := by
    intro U f A
    rw [Joinring.onPairs_siteOp]
    congr 1
    funext u
    simp
  have hB : siteOp (id : Fin n → Fin n) B = B := by
    ext σ τ
    exact Joinring.siteOp_pos fun v hv => absurd ⟨v, rfl⟩ hv
  have h₁ : embedPairWindow (q - K₁) (by omega) (p - K₁) (by omega) Y₁ =
      onPairs q p hqn hpn (siteOp (joinSites n n' q p hqn hpn ∘
        Joinring.pairWin (q - K₁) (by omega) (p - K₁) (by omega)) (Joinring.flat Y₁)) := by
    rw [Joinring.embedPairWindow_eq, Joinring.win, hback]
  have h₂ : B ⊗ₖ (1 : LocalObs spec.d n') = onPairs q p hqn hpn (siteOp (joinSites n n' q p hqn hpn ∘ (Sum.inl ∘ id)) B) := by
    conv_lhs => rw [← hB]
    rw [Joinring.kronecker_one_eq, hback]
  have hmul : ∀ M L : LocalObs spec.d (n + n'), onPairs q p hqn hpn M * onPairs q p hqn hpn L = onPairs q p hqn hpn (M * L) := by
    intro M L
    exact Matrix.submatrix_mul_equiv M L _ _ _
  rw [h₁, h₂, hmul, hmul] at hW
  have hinj : ∀ M L : LocalObs spec.d (n + n'), onPairs q p hqn hpn M = onPairs q p hqn hpn L → M = L := by
    intro M L hML
    ext σ τ
    have h := congrFun (congrFun hML (joinConfig spec.d n n' q p hqn hpn σ)) (joinConfig spec.d n n' q p hqn hpn τ)
    simp only [onPairs, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h
    exact h
  rw [hinj _ _ hW, Joinring.embedTwoWindowsRing_eq]
  refine siteSupported_mul (siteSupported_mul (siteSupported_siteOp _ _ ?_ _) (siteSupported_siteOp _ _ ?_ _))
    (siteSupported_siteOp _ _ ?_ _)
  · rintro (i | j)
    · exact hmem _ fun j' h => absurd h (by simp [Joinring.pairWin])
    · refine hmem _ fun j' h => ?_
      have h' := congrArg Fin.val (Sum.inr_injective h)
      have hj := j.isLt
      simp only [Joinring.shift] at h'
      omega
  · intro i
    exact hmem _ fun j' h => absurd h (by simp)
  · rintro (j | j)
    · have hj := j.isLt
      left
      change q - K₂ + j.val ≤ q + K
      omega
    · right
      change q + n' - K ≤ q + n' - K₂ + j.val
      omega

/-- The geometric localization of the sandwich, without a norm estimate. -/
theorem sandwich_localization
    (spec : SpinChainSpec) (g : OnSiteSymmetry spec) (n n' q p K K₁ K₂ : ℕ) (hn' : 0 < n')
    (hK₁ : K₁ ≤ K) (hK₂ : K₂ ≤ K)
    (hq₁ : K ≤ q) (hq₂ : q + K + 1 ≤ n) (hp₁ : K ≤ p) (hp₂ : p + K + 1 ≤ n')
    (Y₁ : TwoCopyObs spec.d (2 * K₁ + 1)) (Y₂ : TwoCopyObs spec.d (2 * K₂ + 1))
    (B : LocalObs spec.d n) (W : LocalObs spec.d (n + n'))
    (hW : onPairs q p (by omega) (by omega) W =
      embedPairWindow (q - K₁) (by omega) (p - K₁) (by omega) Y₁ *
        (B ⊗ₖ (1 : LocalObs spec.d n')) *
        onPairs q p (by omega) (by omega)
          (embedTwoWindowsRing (q - K₂) (by omega) (q + n' - K₂) (by omega) Y₂))
    (o : ℕ) (ho : o + (n + 2 * K + 1) ≤ n + n') :
    ∃ Z : LocalObs spec.d (n + 2 * K + 1),
      twistedShiftUnitary spec (n + n') (by omega) g ^ (o + (n - q + K)) * W *
        (twistedShiftUnitary spec (n + n') (by omega) g ^ (o + (n - q + K)))ᴴ =
          embedRingWindow o ho Z := by
  have hS := sandwich_support spec n n' q p K K₁ K₂ hn'
    hK₁ hK₂ hq₁ hq₂ hp₁ hp₂ Y₁ Y₂ B W hW
  have hpow := siteSupported_twistedShift_pow spec
    (by omega : 0 < n + n') g hS (o + (n - q + K))
  have hmove :
      shiftedSites (o + (n - q + K))
        {x : Fin (n + n') | x.val ≤ q + K ∨ q + n' - K ≤ x.val} ⊆
      {x : Fin (n + n') | o ≤ x.val ∧ x.val < o + (n + 2 * K + 1)} := by
    intro x hx
    rcases hx with ⟨y, hy, hxy⟩
    change y.val ≤ q + K ∨ q + n' - K ≤ y.val at hy
    change o ≤ x.val ∧ x.val < o + (n + 2 * K + 1)
    have hylt := y.isLt
    rcases hy with hlo | hhi
    · have hsmall : y.val + (o + (n - q + K)) < n + n' := by omega
      rw [Nat.mod_eq_of_lt hsmall] at hxy
      omega
    · have hlarge : n + n' ≤ y.val + (o + (n - q + K)) := by omega
      have hsmall :
          y.val + (o + (n - q + K)) - (n + n') < n + n' := by omega
      have heq :
          y.val + (o + (n - q + K)) =
            (y.val + (o + (n - q + K)) - (n + n')) + (n + n') := by omega
      have hmod :
          (y.val + (o + (n - q + K))) % (n + n') =
            y.val + (o + (n - q + K)) - (n + n') := by
        calc
          (y.val + (o + (n - q + K))) % (n + n') =
              ((y.val + (o + (n - q + K)) - (n + n')) + (n + n')) %
                (n + n') :=
            congrArg (fun t => t % (n + n')) heq
          _ = y.val + (o + (n - q + K)) - (n + n') := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsmall]
      rw [hmod] at hxy
      omega
  exact siteSupported_window o ho _ (siteSupported_mono hmove hpow)

end Sandwich2

/-- An operator of the joined ring that is built from two local operators at the junctions and an arbitrary operator of the
first ring lives on `n + 2 K + 1` neighbouring sites around the twist. A power of the twisted translation moves it to an ordinary window. -/
theorem sandwich_window (spec : SpinChainSpec) (g : OnSiteSymmetry spec) (n n' q p K K₁ K₂ : ℕ) (hn' : 0 < n')
    (hK₁ : K₁ ≤ K) (hK₂ : K₂ ≤ K)
    (hq₁ : K ≤ q) (hq₂ : q + K + 1 ≤ n) (hp₁ : K ≤ p) (hp₂ : p + K + 1 ≤ n')
    (Y₁ : TwoCopyObs spec.d (2 * K₁ + 1)) (Y₂ : TwoCopyObs spec.d (2 * K₂ + 1)) (B : LocalObs spec.d n) (W : LocalObs spec.d (n + n'))
    (hW : onPairs q p (by omega) (by omega) W =
      embedPairWindow (q - K₁) (by omega) (p - K₁) (by omega) Y₁ * (B ⊗ₖ (1 : LocalObs spec.d n')) *
        onPairs q p (by omega) (by omega) (embedTwoWindowsRing (q - K₂) (by omega) (q + n' - K₂) (by omega) Y₂))
    (b : ℝ) (hb : ∀ v, vecNorm (W *ᵥ v) ≤ b * vecNorm v)
    (o : ℕ) (ho : o + (n + 2 * K + 1) ≤ n + n') :
    ∃ Z : LocalObs spec.d (n + 2 * K + 1), (∀ σ τ, ‖Z σ τ‖ ≤ b) ∧
      twistedShiftUnitary spec (n + n') (by omega) g ^ (o + (n - q + K)) * W *
        (twistedShiftUnitary spec (n + n') (by omega) g ^ (o + (n - q + K)))ᴴ = embedRingWindow o ho Z := by
  classical
  obtain ⟨Z, hZ⟩ := Sandwich2.sandwich_localization
    spec g n n' q p K K₁ K₂ hn' hK₁ hK₂ hq₁ hq₂ hp₁ hp₂ Y₁ Y₂ B W hW o ho
  refine ⟨Z, ?_, hZ⟩
  have hT := twistedShiftUnitary_unitary spec (n + n') (by omega) g
  have hpow := Sandwich2.unitary_pow hT.1 hT.2 (o + (n - q + K))
  apply Sandwich2.window_entry_norm_le
    (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd) o ho Z
  intro σ τ
  rw [← hZ]
  exact Sandwich2.entry_norm_le_of_mulVec_bound _
    (Sandwich2.conjugate_mulVec_bound hpow.1 hpow.2 W hb) σ τ

end UniqueGroundState1DSpectralGap
