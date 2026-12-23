-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.NearGround
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_ReconnectionMath
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_StripEntropyLimit

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # From long rings to the line -/

namespace Transfer

private theorem entrySum_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) :
    0 ≤ entrySum A := by
  unfold entrySum
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => norm_nonneg (A i j)

private theorem entrySum_le_of_entry_bound {ι κ : Type*}
    [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (b : ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ b) :
    entrySum A ≤ (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * b := by
  classical
  calc
    entrySum A ≤ ∑ _i : ι, ∑ _j : κ, b := by
      unfold entrySum
      exact Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hA i j
    _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * b := by
      simp [mul_assoc]

private theorem entrySum_conjTranspose {ι κ : Type*}
    [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    entrySum Aᴴ = entrySum A := by
  classical
  simp only [entrySum, Matrix.conjTranspose_apply, norm_star]
  exact Finset.sum_comm

private theorem entrySum_add_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    entrySum (A + B) ≤ entrySum A + entrySum B := by
  classical
  unfold entrySum
  calc
    (∑ i, ∑ j, ‖(A + B) i j‖) ≤
        ∑ i, ∑ j, (‖A i j‖ + ‖B i j‖) := by
      exact Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => norm_add_le (A i j) (B i j)
    _ = (∑ i, ∑ j, ‖A i j‖) + ∑ i, ∑ j, ‖B i j‖ := by
      simp only [Finset.sum_add_distrib]

private theorem entrySum_neg {ι κ : Type*}
    [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    entrySum (-A) = entrySum A := by
  simp [entrySum]

private theorem entrySum_sub_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℂ) :
    entrySum (A - B) ≤ entrySum A + entrySum B := by
  simpa only [sub_eq_add_neg, entrySum_neg] using entrySum_add_le A (-B)

private theorem entrySum_smul {ι κ : Type*}
    [Fintype ι] [Fintype κ] (c : ℂ) (A : Matrix ι κ ℂ) :
    entrySum (c • A) = ‖c‖ * entrySum A := by
  change (∑ i, ∑ j, ‖c * A i j‖) = ‖c‖ * entrySum A
  simp only [norm_mul, entrySum, Finset.mul_sum]

private theorem entrySum_mul_le {ι κ η : Type*}
    [Fintype ι] [Fintype κ] [Fintype η]
    (A : Matrix ι κ ℂ) (B : Matrix κ η ℂ) :
    entrySum (A * B) ≤ entrySum A * entrySum B := by
  classical
  have hrow (j : κ) : (∑ k : η, ‖B j k‖) ≤ entrySum B := by
    unfold entrySum
    exact Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg fun k _ => norm_nonneg (B j k))
      (Finset.mem_univ j)
  calc
    entrySum (A * B) ≤ ∑ i : ι, ∑ k : η, ∑ j : κ,
        ‖A i j‖ * ‖B j k‖ := by
      unfold entrySum
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
      change ‖∑ j : κ, A i j * B j k‖ ≤
        ∑ j : κ, ‖A i j‖ * ‖B j k‖
      calc
        ‖∑ j : κ, A i j * B j k‖ ≤ ∑ j : κ, ‖A i j * B j k‖ :=
          norm_sum_le _ _
        _ = ∑ j : κ, ‖A i j‖ * ‖B j k‖ := by
          simp only [norm_mul]
    _ = ∑ i : ι, ∑ j : κ, ‖A i j‖ * (∑ k : η, ‖B j k‖) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ i : ι, ∑ j : κ, ‖A i j‖ * entrySum B := by
      exact Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hrow j) (norm_nonneg (A i j))
    _ = entrySum A * entrySum B := by
      simp only [entrySum, Finset.sum_mul]

private theorem entrySum_commutator_le {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (H X : Matrix ι ι ℂ) (q : ℝ) (hX : entrySum X ≤ q) :
    entrySum (H * X - X * H) ≤ 2 * entrySum H * q := by
  have hH : 0 ≤ entrySum H := entrySum_nonneg H
  calc
    entrySum (H * X - X * H) ≤ entrySum (H * X) + entrySum (X * H) :=
      entrySum_sub_le _ _
    _ ≤ entrySum H * entrySum X + entrySum X * entrySum H :=
      add_le_add (entrySum_mul_le H X) (entrySum_mul_le X H)
    _ = 2 * entrySum H * entrySum X := by ring
    _ ≤ 2 * entrySum H * q :=
      mul_le_mul_of_nonneg_left hX (by positivity)

/-- Entry-sum bounds for the norm, mean, energy, and residual polynomials
associated with a bounded matrix and a fixed local Hamiltonian. -/
private theorem entrySum_polynomial_uniform {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (q R : ℝ) (hq : 0 ≤ q) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ X : Matrix ι ι ℂ, entrySum X ≤ q →
        let C := H * X - X * H
        entrySum (Xᴴ * X) ≤ B ∧
        entrySum X ≤ B ∧
        entrySum (Xᴴ * C) ≤ B ∧
        ∀ c : ℂ, ‖c‖ ≤ R →
          entrySum ((C - c • X)ᴴ * (C - c • X)) ≤ B := by
  let t : ℝ := 2 * entrySum H * q
  let s : ℝ := t + R * q
  let B : ℝ := q * q + q + q * t + s * s
  have hH : 0 ≤ entrySum H := entrySum_nonneg H
  have ht : 0 ≤ t := by
    dsimp only [t]
    positivity
  have hs : 0 ≤ s := by
    dsimp only [s]
    positivity
  have hqq : 0 ≤ q * q := mul_nonneg hq hq
  have hqt : 0 ≤ q * t := mul_nonneg hq ht
  have hss : 0 ≤ s * s := mul_nonneg hs hs
  have hB : 0 ≤ B := by
    dsimp only [B]
    linarith
  have hqqB : q * q ≤ B := by
    dsimp only [B]
    linarith
  have hqB : q ≤ B := by
    dsimp only [B]
    linarith
  have hqtB : q * t ≤ B := by
    dsimp only [B]
    linarith
  have hssB : s * s ≤ B := by
    dsimp only [B]
    linarith
  refine ⟨B, hB, ?_⟩
  intro X hX
  let C : Matrix ι ι ℂ := H * X - X * H
  have hC : entrySum C ≤ t := by
    exact entrySum_commutator_le H X q hX
  have hnorm : entrySum (Xᴴ * X) ≤ q * q := by
    calc
      entrySum (Xᴴ * X) ≤ entrySum Xᴴ * entrySum X :=
        entrySum_mul_le _ _
      _ = entrySum X * entrySum X := by rw [entrySum_conjTranspose]
      _ ≤ q * q := mul_le_mul hX hX (entrySum_nonneg X) hq
  have henergy : entrySum (Xᴴ * C) ≤ q * t := by
    calc
      entrySum (Xᴴ * C) ≤ entrySum Xᴴ * entrySum C :=
        entrySum_mul_le _ _
      _ = entrySum X * entrySum C := by rw [entrySum_conjTranspose]
      _ ≤ q * t := mul_le_mul hX hC (entrySum_nonneg C) hq
  refine ⟨hnorm.trans hqqB, hX.trans hqB, henergy.trans hqtB, ?_⟩
  intro c hc
  have hscaled : entrySum (c • X) ≤ R * q := by
    rw [entrySum_smul]
    exact mul_le_mul hc hX (entrySum_nonneg X) hR
  have hres : entrySum (C - c • X) ≤ s := by
    calc
      entrySum (C - c • X) ≤ entrySum C + entrySum (c • X) :=
        entrySum_sub_le _ _
      _ ≤ t + R * q := add_le_add hC hscaled
      _ = s := rfl
  have hresSq :
      entrySum ((C - c • X)ᴴ * (C - c • X)) ≤ s * s := by
    calc
      entrySum ((C - c • X)ᴴ * (C - c • X)) ≤
          entrySum (C - c • X)ᴴ * entrySum (C - c • X) :=
        entrySum_mul_le _ _
      _ = entrySum (C - c • X) * entrySum (C - c • X) := by
        rw [entrySum_conjTranspose]
      _ ≤ s * s :=
        mul_le_mul hres hres (entrySum_nonneg (C - c • X)) hs
  exact hresSq.trans hssB

private theorem norm_entry_le_entrySum {ι κ : Type*}
    [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (i : ι) (j : κ) :
    ‖A i j‖ ≤ entrySum A := by
  classical
  have hrow : ‖A i j‖ ≤ ∑ k : κ, ‖A i k‖ :=
    Finset.single_le_sum (fun k _ => norm_nonneg (A i k)) (Finset.mem_univ j)
  have hall : (∑ k : κ, ‖A i k‖) ≤ entrySum A := by
    unfold entrySum
    exact Finset.single_le_sum
      (fun l _ => Finset.sum_nonneg fun k _ => norm_nonneg (A l k))
      (Finset.mem_univ i)
  exact hrow.trans hall

/-- A coarse amplification bound suffices because the ambient window is fixed. -/
private theorem entrySum_embedSubinterval_le {d m n : ℕ}
    (off : ℕ) (h : off + m ≤ n) (A : LocalObs d m) :
    entrySum (embedSubinterval off h A) ≤
      (Fintype.card (Fin n → Fin d) : ℝ) *
        (Fintype.card (Fin n → Fin d) : ℝ) * entrySum A := by
  classical
  apply entrySum_le_of_entry_bound _ (entrySum A)
  intro σ τ
  dsimp only [embedSubinterval]
  split_ifs
  · exact norm_entry_le_entrySum A _ _
  · simpa only [norm_zero] using entrySum_nonneg A

/-- Consistency identifies a subinterval evaluation without translation invariance. -/
private theorem eval_embedSubinterval {d m n : ℕ} (ω : InfiniteLineState d)
    (a : ℤ) (off : ℕ) (h : off + m ≤ n) (A : LocalObs d m) :
    ω.eval a n (embedSubinterval off h A) =
      ω.eval (a + (off : ℤ)) m A := by
  obtain ⟨right, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa only [shiftEmbed_eq_embedSubinterval, add_sub_cancel_right] using
    ω.map_shiftEmbed (a + (off : ℤ)) off m right A

private theorem embedRingWindow_offset_eq_transfer {d len n : ℕ}
    {off₁ off₂ : ℕ} (h₁ : off₁ + len ≤ n) (h₂ : off₂ + len ≤ n)
    (hoff : off₁ = off₂) (A : LocalObs d len) :
    embedRingWindow off₁ h₁ A = embedRingWindow off₂ h₂ A := by
  cases hoff
  rfl

private theorem embedRingWindow_embedSubinterval_transfer {d len₁ len₂ n : ℕ}
    (off₁ off₂ : ℕ) (h₁ : off₁ + len₁ ≤ n) (h₂ : off₂ + len₂ ≤ len₁)
    (A : LocalObs d len₂) :
    embedRingWindow off₁ h₁ (embedSubinterval off₂ h₂ A) =
      embedRingWindow (off₁ + off₂) (by omega) A := by
  change embedSubinterval off₁ h₁ (embedSubinterval off₂ h₂ A) =
    embedSubinterval (off₁ + off₂) (by omega) A
  rw [embedSubinterval_comp]

private theorem mulVec_assoc_transfer {ι κ η : Type*}
    [Fintype ι] [Fintype κ] [Fintype η]
    (A : Matrix ι κ ℂ) (B : Matrix κ η ℂ) (v : η → ℂ) :
    (A * B) *ᵥ v = A *ᵥ (B *ᵥ v) := by
  classical
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem adjoint_mulVec_dot_transfer {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (u : κ → ℂ) (v : ι → ℂ) :
    star (A *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Aᴴ *ᵥ v) := by
  classical
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- A uniform entry-sum bound converts window convergence into an absolute error bound. -/
private theorem ground_window_bounded (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (K : ℕ) (B δ : ℝ)
    (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧
      ∀ (N : ℕ) (hN : 1 ≤ N) (off : ℕ)
        (h : off + (2 * K + 1) ≤ N),
        M ≤ off → off + (2 * K + 1) + M ≤ N →
        ∀ (g : OnSiteSymmetry spec) (ψ : (Fin N → Fin spec.d) → ℂ),
          star ψ ⬝ᵥ ψ = 1 →
          ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ ψ =
            (ringGroundEnergy spec N hN g : ℂ) • ψ →
          ∀ A : LocalObs spec.d (2 * K + 1), entrySum A ≤ B →
            ‖ω.eval (-(K : ℤ)) (2 * K + 1) A -
              star ψ ⬝ᵥ (embedRingWindow off h A *ᵥ ψ)‖ ≤ δ := by
  let τ : ℝ := δ / (B + 1)
  have hBp : 0 < B + 1 := by linarith
  have hτ : 0 < τ := div_pos hδ hBp
  obtain ⟨M, hM, hwindow⟩ :=
    nearGround_window spec ω hω huniq K τ hτ
  refine ⟨M, hM, ?_⟩
  intro N hN off h hlo hhi g ψ hψ hground A hA
  have henergy :
      (star ψ ⬝ᵥ
        (ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ ψ)).re ≤
        ringGroundEnergy spec N hN g + 1 / (M : ℝ) := by
    rw [hground, dotProduct_smul, hψ]
    simp only [smul_eq_mul, mul_one, Complex.ofReal_re]
    exact le_add_of_nonneg_right
      (div_nonneg zero_le_one (Nat.cast_nonneg M))
  have hcompare := hwindow N hN off h hlo hhi g ψ hψ henergy A
  have hsize : entrySum A ≤ B + 1 := by linarith
  calc
    ‖ω.eval (-(K : ℤ)) (2 * K + 1) A -
        star ψ ⬝ᵥ (embedRingWindow off h A *ᵥ ψ)‖ =
        ‖star ψ ⬝ᵥ (embedRingWindow off h A *ᵥ ψ) -
          ω.eval (-(K : ℤ)) (2 * K + 1) A‖ := norm_sub_rev _ _
    _ ≤ τ * entrySum A := hcompare
    _ ≤ τ * (B + 1) := mul_le_mul_of_nonneg_left hsize hτ.le
    _ = δ := by
      dsimp only [τ]
      exact div_mul_cancel₀ δ (ne_of_gt hBp)

/-- The commutator identifies the energy and residual observables in a fixed
centered window. -/
private theorem local_transfer_dynamical_identities (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (len : ℕ) :
    let K : ℕ := len + 2 * spec.r
    let F : LocalObs spec.d ((spec.r - 1) + len + (spec.r - 1)) →
        LocalObs spec.d (2 * K + 1) :=
      fun A => embedSubinterval (K - (spec.r - 1)) (by dsimp only [K]; omega) A
    ∀ (N : ℕ) (hN : 1 ≤ N) (o : ℕ) (h : o + len ≤ N)
      (_hlo : K + spec.r ≤ o)
      (hhi : o + (2 * K + 1) + spec.r ≤ N),
      ∀ (g : OnSiteSymmetry spec) (ψ : (Fin N → Fin spec.d) → ℂ),
        ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ ψ =
          (ringGroundEnergy spec N hN g : ℂ) • ψ →
        ∀ Z : LocalObs spec.d len,
          let X := shiftEmbed (spec.r - 1) len (spec.r - 1) Z
          let C := meetingHam spec len * X - X * meetingHam spec len
          let w := embedRingWindow o h Z *ᵥ ψ
          let Hw :=
            ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ w
          let hwin : o - K + (2 * K + 1) ≤ N := by omega
          let D : LocalObs spec.d (2 * K + 1) → ℂ := fun A =>
            ω.eval (-(K : ℤ)) (2 * K + 1) A -
              star ψ ⬝ᵥ (embedRingWindow (o - K) hwin A *ᵥ ψ)
          (localEnergy spec ω 0 len Z -
            star w ⬝ᵥ
              (Hw - (ringGroundEnergy spec N hN g : ℂ) • w) =
                D (F (Xᴴ * C))) ∧
          ∀ lam : ℝ,
            localResidualSq spec ω 0 len lam Z -
              star (Hw - ((ringGroundEnergy spec N hN g + lam : ℝ) : ℂ) • w) ⬝ᵥ
                (Hw - ((ringGroundEnergy spec N hN g + lam : ℝ) : ℂ) • w) =
              D (F ((C - (lam : ℂ) • X)ᴴ * (C - (lam : ℂ) • X))) := by
  classical
  dsimp only
  intro N hN o h hlo hhi g ψ hground Z
  let K : ℕ := len + 2 * spec.r
  let a : ℕ := spec.r - 1
  let L : ℕ := a + len + a
  change K + spec.r ≤ o at hlo
  change o + (2 * K + 1) + spec.r ≤ N at hhi
  have haK : a ≤ K := by
    dsimp only [a, K]
    omega
  have hKo : K ≤ o := by omega
  have hlen : L ≤ 2 * K + 1 := by
    dsimp only [L, a, K]
    omega
  have hfit : K - a + L ≤ 2 * K + 1 := by
    dsimp only [L, a, K]
    omega
  have hwin : o - K + (2 * K + 1) ≤ N := by omega
  have hbound : o - a + L ≤ N := by omega
  have hcomm_lo : spec.r ≤ o - a := by omega
  have hcomm_hi : o - a + L + spec.r ≤ N := by omega
  let F : LocalObs spec.d L → LocalObs spec.d (2 * K + 1) :=
    fun A => embedSubinterval (K - a) hfit A
  let J : LocalObs spec.d L → LocalObs spec.d N :=
    fun A => embedRingWindow (o - a) hbound A
  let X : LocalObs spec.d L := shiftEmbed a len a Z
  let C : LocalObs spec.d L := meetingHam spec len * X - X * meetingHam spec len
  let H : LocalObs spec.d N :=
    ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g
  let E : ℝ := ringGroundEnergy spec N hN g
  let w := embedRingWindow o h Z *ᵥ ψ
  let Hw := H *ᵥ w
  change H *ᵥ ψ = (E : ℂ) • ψ at hground
  have hFline (A : LocalObs spec.d L) :
      ω.eval (-(K : ℤ)) (2 * K + 1) (F A) =
        ω.eval (-(a : ℤ)) L A := by
    change ω.eval (-(K : ℤ)) (2 * K + 1)
      (embedSubinterval (K - a) hfit A) = _
    rw [eval_embedSubinterval]
    have hidx : -(K : ℤ) + ((K - a : ℕ) : ℤ) = -(a : ℤ) := by omega
    rw [hidx]
  have hFembed (A : LocalObs spec.d L) :
      embedRingWindow (o - K) hwin (F A) = J A := by
    change embedRingWindow (o - K) hwin
      (embedSubinterval (K - a) hfit A) = _
    rw [embedRingWindow_embedSubinterval_transfer]
    exact embedRingWindow_offset_eq_transfer _ hbound (by omega) A
  have hJX : J X = embedRingWindow o h Z := by
    change embedRingWindow (o - a) hbound (shiftEmbed a len a Z) = _
    rw [shiftEmbed_eq_embedSubinterval,
      embedRingWindow_embedSubinterval_transfer]
    exact embedRingWindow_offset_eq_transfer _ h (by omega) Z
  have hJmul (A B : LocalObs spec.d L) : J (A * B) = J A * J B := by
    dsimp only [J]
    rw [embedRingWindow_mul]
  have hJstar (A : LocalObs spec.d L) : J Aᴴ = (J A)ᴴ := by
    dsimp only [J]
    rw [embedRingWindow_conjTranspose]
  have hJsub (A B : LocalObs spec.d L) : J (A - B) = J A - J B := by
    dsimp only [J]
    rw [embedRingWindow_sub]
  have hJsmul (c : ℂ) (A : LocalObs spec.d L) : J (c • A) = c • J A := by
    change embedSubinterval (o - a) hbound (c • A) =
      c • embedSubinterval (o - a) hbound A
    rw [embedSubinterval_smul]
  have hcomm := embedRingWindow_localCommutator spec len (o - a) N
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) hcomm_lo hcomm_hi g Z
  change H * J X - J X * H = J C at hcomm
  have hvec : Hw - (E : ℂ) • w = J C *ᵥ ψ := by
    change H *ᵥ (embedRingWindow o h Z *ᵥ ψ) -
      (E : ℂ) • (embedRingWindow o h Z *ᵥ ψ) = _
    rw [← hJX]
    calc
      H *ᵥ (J X *ᵥ ψ) - (E : ℂ) • (J X *ᵥ ψ) =
          (H * J X - J X * H) *ᵥ ψ := by
        simp only [Matrix.sub_mulVec, mulVec_assoc_transfer, hground,
          Matrix.mulVec_smul]
      _ = J C *ᵥ ψ := by rw [hcomm]
  have hJenergy :
      star w ⬝ᵥ (Hw - (E : ℂ) • w) =
        star ψ ⬝ᵥ (J (Xᴴ * C) *ᵥ ψ) := by
    rw [hvec]
    change star (embedRingWindow o h Z *ᵥ ψ) ⬝ᵥ (J C *ᵥ ψ) = _
    rw [← hJX, adjoint_mulVec_dot_transfer, hJmul, hJstar,
      mulVec_assoc_transfer]
  have hshift (lam : ℝ) :
      Hw - ((E + lam : ℝ) : ℂ) • w =
        J (C - (lam : ℂ) • X) *ᵥ ψ := by
    calc
      Hw - ((E + lam : ℝ) : ℂ) • w =
          (Hw - (E : ℂ) • w) - (lam : ℂ) • w := by
        rw [Complex.ofReal_add, add_smul]
        abel
      _ = J C *ᵥ ψ - (lam : ℂ) • w := by rw [hvec]
      _ = J (C - (lam : ℂ) • X) *ᵥ ψ := by
        rw [hJsub C ((lam : ℂ) • X), hJsmul (lam : ℂ) X,
          Matrix.sub_mulVec, Matrix.smul_mulVec, hJX]
  have hJresidual (lam : ℝ) :
      star (Hw - ((E + lam : ℝ) : ℂ) • w) ⬝ᵥ
          (Hw - ((E + lam : ℝ) : ℂ) • w) =
        star ψ ⬝ᵥ
          (J ((C - (lam : ℂ) • X)ᴴ * (C - (lam : ℂ) • X)) *ᵥ ψ) := by
    simp only [hshift, adjoint_mulVec_dot_transfer, hJmul, hJstar,
      mulVec_assoc_transfer]
  have hlineEnergy :
      localEnergy spec ω 0 len Z =
        ω.eval (-(a : ℤ)) L (Xᴴ * C) := by
    change ω.eval (0 - (a : ℤ)) L (Xᴴ * C) = _
    rw [zero_sub]
  have hlineResidual (lam : ℝ) :
      localResidualSq spec ω 0 len lam Z =
        ω.eval (-(a : ℤ)) L
          ((C - (lam : ℂ) • X)ᴴ * (C - (lam : ℂ) • X)) := by
    change ω.eval (0 - (a : ℤ)) L
      ((C - (lam : ℂ) • X)ᴴ * (C - (lam : ℂ) • X)) = _
    rw [zero_sub]
  change
    (localEnergy spec ω 0 len Z -
        star w ⬝ᵥ (Hw - (E : ℂ) • w) =
      ω.eval (-(K : ℤ)) (2 * K + 1) (F (Xᴴ * C)) -
        star ψ ⬝ᵥ
          (embedRingWindow (o - K) hwin (F (Xᴴ * C)) *ᵥ ψ)) ∧
    ∀ lam : ℝ,
      localResidualSq spec ω 0 len lam Z -
          star (Hw - ((E + lam : ℝ) : ℂ) • w) ⬝ᵥ
            (Hw - ((E + lam : ℝ) : ℂ) • w) =
        ω.eval (-(K : ℤ)) (2 * K + 1)
            (F ((C - (lam : ℂ) • X)ᴴ * (C - (lam : ℂ) • X))) -
          star ψ ⬝ᵥ
            (embedRingWindow (o - K) hwin
              (F ((C - (lam : ℂ) • X)ᴴ * (C - (lam : ℂ) • X))) *ᵥ ψ)
  constructor
  · rw [hlineEnergy, hJenergy, hFline, hFembed]
  · intro lam
    rw [hlineResidual, hJresidual, hFline, hFembed]

/-- Padding and a common centered-window embedding give exact representations
of the four differences. The embedding has a fixed entry-sum amplification factor. -/
private theorem local_transfer_embedding_data (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (len : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    ∃ (K : ℕ) (q e : ℝ)
      (F : LocalObs spec.d ((spec.r - 1) + len + (spec.r - 1)) →
        LocalObs spec.d (2 * K + 1)),
      0 ≤ q ∧ 0 ≤ e ∧
      (∀ Z : LocalObs spec.d len, (∀ σ τ, ‖Z σ τ‖ ≤ b) →
        entrySum (shiftEmbed (spec.r - 1) len (spec.r - 1) Z) ≤ q) ∧
      (∀ A : LocalObs spec.d ((spec.r - 1) + len + (spec.r - 1)),
        entrySum (F A) ≤ e * entrySum A) ∧
      ∀ (N : ℕ) (hN : 1 ≤ N) (o : ℕ) (h : o + len ≤ N)
        (_hlo : K + spec.r ≤ o)
        (hhi : o + (2 * K + 1) + spec.r ≤ N),
        ∀ (g : OnSiteSymmetry spec) (ψ : (Fin N → Fin spec.d) → ℂ),
          ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ ψ =
            (ringGroundEnergy spec N hN g : ℂ) • ψ →
          ∀ Z : LocalObs spec.d len, (∀ σ τ, ‖Z σ τ‖ ≤ b) →
            let X := shiftEmbed (spec.r - 1) len (spec.r - 1) Z
            let C := meetingHam spec len * X - X * meetingHam spec len
            let w := embedRingWindow o h Z *ᵥ ψ
            let Hw :=
              ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ w
            let hwin : o - K + (2 * K + 1) ≤ N := by omega
            let D : LocalObs spec.d (2 * K + 1) → ℂ := fun A =>
              ω.eval (-(K : ℤ)) (2 * K + 1) A -
                star ψ ⬝ᵥ (embedRingWindow (o - K) hwin A *ᵥ ψ)
            (ω.eval 0 len (Zᴴ * Z) - star w ⬝ᵥ w = D (F (Xᴴ * X))) ∧
            (ω.eval 0 len Z - star ψ ⬝ᵥ w = D (F X)) ∧
            (localEnergy spec ω 0 len Z -
              star w ⬝ᵥ
                (Hw - (ringGroundEnergy spec N hN g : ℂ) • w) =
                  D (F (Xᴴ * C))) ∧
            ∀ lam : ℝ,
              localResidualSq spec ω 0 len lam Z -
                star (Hw - ((ringGroundEnergy spec N hN g + lam : ℝ) : ℂ) • w) ⬝ᵥ
                  (Hw - ((ringGroundEnergy spec N hN g + lam : ℝ) : ℂ) • w) =
                D (F ((C - (lam : ℂ) • X)ᴴ * (C - (lam : ℂ) • X))) := by
  classical
  let K : ℕ := len + 2 * spec.r
  let a : ℕ := spec.r - 1
  have haK : a ≤ K := by
    dsimp only [a, K]
    omega
  have hfit : K - a + (a + len + a) ≤ 2 * K + 1 := by
    dsimp only [a, K]
    omega
  let F : LocalObs spec.d (a + len + a) → LocalObs spec.d (2 * K + 1) :=
    fun A => embedSubinterval (K - a) hfit A
  let q : ℝ :=
    (Fintype.card (Fin (a + len + a) → Fin spec.d) : ℝ) *
      (Fintype.card (Fin (a + len + a) → Fin spec.d) : ℝ) * b
  let e : ℝ :=
    (Fintype.card (Fin (2 * K + 1) → Fin spec.d) : ℝ) *
      (Fintype.card (Fin (2 * K + 1) → Fin spec.d) : ℝ)
  have hq : 0 ≤ q := by
    dsimp only [q]
    positivity
  have he : 0 ≤ e := by
    dsimp only [e]
    positivity
  refine ⟨K, q, e, F, hq, he, ?_, ?_, ?_⟩
  · intro Z hZ
    apply entrySum_le_of_entry_bound _ b
    intro σ τ
    dsimp only [shiftEmbed]
    split_ifs
    · exact hZ _ _
    · simpa only [norm_zero] using hb
  · intro A
    exact entrySum_embedSubinterval_le (K - a) hfit A
  · intro N hN o h hlo hhi g ψ hground Z hZ
    let X := shiftEmbed a len a Z
    have hwin : o - K + (2 * K + 1) ≤ N := by omega
    have hidx : -(K : ℤ) + ((K - a : ℕ) : ℤ) = -(a : ℤ) := by
      omega
    have hFline (A : LocalObs spec.d (a + len + a)) :
        ω.eval (-(K : ℤ)) (2 * K + 1) (F A) =
          ω.eval (-(a : ℤ)) (a + len + a) A := by
      change ω.eval (-(K : ℤ)) (2 * K + 1)
        (embedSubinterval (K - a) hfit A) = _
      rw [eval_embedSubinterval, hidx]
    have hXline :
        ω.eval (-(a : ℤ)) (a + len + a) X = ω.eval 0 len Z := by
      simpa only [zero_sub] using ω.map_shiftEmbed 0 a len a Z
    have hnormline :
        ω.eval (-(a : ℤ)) (a + len + a) (Xᴴ * X) =
          ω.eval 0 len (Zᴴ * Z) := by
      change ω.eval (-(a : ℤ)) (a + len + a)
        ((shiftEmbed a len a Z)ᴴ * shiftEmbed a len a Z) = _
      rw [shiftEmbed_conjTranspose, ← shiftEmbed_mul]
      simpa only [zero_sub] using ω.map_shiftEmbed 0 a len a (Zᴴ * Z)
    have hFringX :
        embedRingWindow (o - K) hwin (F X) = embedRingWindow o h Z := by
      change embedRingWindow (o - K) hwin
        (embedSubinterval (K - a) hfit (shiftEmbed a len a Z)) = _
      rw [embedRingWindow_embedSubinterval_transfer,
        shiftEmbed_eq_embedSubinterval,
        embedRingWindow_embedSubinterval_transfer]
      have hoff : (o - K + (K - a)) + a = o := by omega
      exact embedRingWindow_offset_eq_transfer _ h hoff Z
    have hFringNorm :
        embedRingWindow (o - K) hwin (F (Xᴴ * X)) =
          (embedRingWindow o h Z)ᴴ * embedRingWindow o h Z := by
      change embedRingWindow (o - K) hwin
        (embedSubinterval (K - a) hfit (Xᴴ * X)) = _
      rw [embedSubinterval_mul, embedRingWindow_mul,
        ← embedSubinterval_conjTranspose, ← embedRingWindow_conjTranspose]
      change (embedRingWindow (o - K) hwin (F X))ᴴ *
        embedRingWindow (o - K) hwin (F X) = _
      simp only [hFringX]
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · change
        ω.eval 0 len (Zᴴ * Z) -
            star (embedRingWindow o h Z *ᵥ ψ) ⬝ᵥ
              (embedRingWindow o h Z *ᵥ ψ) =
          ω.eval (-(K : ℤ)) (2 * K + 1) (F (Xᴴ * X)) -
            star ψ ⬝ᵥ
              (embedRingWindow (o - K) hwin (F (Xᴴ * X)) *ᵥ ψ)
      rw [hFline, hnormline, hFringNorm,
        adjoint_mulVec_dot_transfer, mulVec_assoc_transfer]
    · change
        ω.eval 0 len Z - star ψ ⬝ᵥ (embedRingWindow o h Z *ᵥ ψ) =
          ω.eval (-(K : ℤ)) (2 * K + 1) (F X) -
            star ψ ⬝ᵥ (embedRingWindow (o - K) hwin (F X) *ᵥ ψ)
      rw [hFline, hXline, hFringX]
    · exact (local_transfer_dynamical_identities spec ω len)
        N hN o h hlo hhi g ψ hground Z

/-- The four local expressions can be represented by uniformly bounded observables
in a common centered window. This assertion uses only local matrix algebra and
consistency of the line state. -/
private theorem local_transfer_observables (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (len : ℕ) (b R : ℝ)
    (hb : 0 ≤ b) (hR : 0 ≤ R) :
    ∃ K : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (N : ℕ) (hN : 1 ≤ N) (o : ℕ) (h : o + len ≤ N)
        (_hlo : K + spec.r ≤ o)
        (hhi : o + (2 * K + 1) + spec.r ≤ N),
        ∀ (g : OnSiteSymmetry spec) (ψ : (Fin N → Fin spec.d) → ℂ),
          ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ ψ =
            (ringGroundEnergy spec N hN g : ℂ) • ψ →
          ∀ Z : LocalObs spec.d len, (∀ σ τ, ‖Z σ τ‖ ≤ b) →
            let w := embedRingWindow o h Z *ᵥ ψ
            let Hw :=
              ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ w
            let hwin : o - K + (2 * K + 1) ≤ N := by omega
            let D : LocalObs spec.d (2 * K + 1) → ℂ := fun A =>
              ω.eval (-(K : ℤ)) (2 * K + 1) A -
                star ψ ⬝ᵥ (embedRingWindow (o - K) hwin A *ᵥ ψ)
            (∃ A : LocalObs spec.d (2 * K + 1),
              entrySum A ≤ B ∧
                ω.eval 0 len (Zᴴ * Z) - star w ⬝ᵥ w = D A) ∧
            (∃ A : LocalObs spec.d (2 * K + 1),
              entrySum A ≤ B ∧
                ω.eval 0 len Z - star ψ ⬝ᵥ w = D A) ∧
            (∃ A : LocalObs spec.d (2 * K + 1),
              entrySum A ≤ B ∧
                localEnergy spec ω 0 len Z -
                  star w ⬝ᵥ
                    (Hw - (ringGroundEnergy spec N hN g : ℂ) • w) = D A) ∧
            ∀ lam : ℝ, |lam| ≤ R →
              ∃ A : LocalObs spec.d (2 * K + 1),
                entrySum A ≤ B ∧
                  localResidualSq spec ω 0 len lam Z -
                    star (Hw - ((ringGroundEnergy spec N hN g + lam : ℝ) : ℂ) • w) ⬝ᵥ
                      (Hw - ((ringGroundEnergy spec N hN g + lam : ℝ) : ℂ) • w) =
                    D A := by
  obtain ⟨K, q, e, F, hq, he, hpad, hF, halgebra⟩ :=
    local_transfer_embedding_data spec ω len b hb
  obtain ⟨B, hB, hbounds⟩ :=
    entrySum_polynomial_uniform (meetingHam spec len) q R hq hR
  refine ⟨K, e * B, mul_nonneg he hB, ?_⟩
  intro N hN o h hlo hhi g ψ hground Z hZ
  let X := shiftEmbed (spec.r - 1) len (spec.r - 1) Z
  let C := meetingHam spec len * X - X * meetingHam spec len
  have hX : entrySum X ≤ q := hpad Z hZ
  rcases hbounds X hX with ⟨hnormB, hmeanB, henergyB, hresB⟩
  have hrep := halgebra N hN o h hlo hhi g ψ hground Z hZ
  dsimp only at hrep
  rcases hrep with ⟨hnorm, hmean, henergy, hresidual⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨F (Xᴴ * X), ?_, ?_⟩
    · exact (hF _).trans (mul_le_mul_of_nonneg_left hnormB he)
    · exact hnorm
  · refine ⟨F X, ?_, ?_⟩
    · exact (hF _).trans (mul_le_mul_of_nonneg_left hmeanB he)
    · exact hmean
  · refine ⟨F (Xᴴ * C), ?_, ?_⟩
    · exact (hF _).trans (mul_le_mul_of_nonneg_left henergyB he)
    · exact henergy
  · intro lam hlam
    have hlamC : ‖(lam : ℂ)‖ ≤ R := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hlam
    refine ⟨F ((C - (lam : ℂ) • X)ᴴ * (C - (lam : ℂ) • X)), ?_, ?_⟩
    · exact (hF _).trans
        (mul_le_mul_of_nonneg_left (hresB (lam : ℂ) hlamC) he)
    · exact hresidual lam

end Transfer

/-- Expectation values, energies and residuals of a local operator of bounded entries on a ground vector of a long ring are close to
those on the line. The length of the window is fixed, the operator may change with the ring. -/
theorem ring_to_line (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (len : ℕ) (b R δ : ℝ) (hb : 0 ≤ b) (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ (N : ℕ) (hN : 1 ≤ N) (o : ℕ) (h : o + len ≤ N), M ≤ o → o + len + M ≤ N →
      ∀ (g : OnSiteSymmetry spec) (ψ : (Fin N → Fin spec.d) → ℂ), star ψ ⬝ᵥ ψ = 1 →
        ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ ψ = (ringGroundEnergy spec N hN g : ℂ) • ψ →
        ∀ Z : LocalObs spec.d len, (∀ σ τ, ‖Z σ τ‖ ≤ b) →
          let w := embedRingWindow o h Z *ᵥ ψ
          let Hw := ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ w
          ‖ω.eval 0 len (Zᴴ * Z) - star w ⬝ᵥ w‖ ≤ δ ∧
          ‖ω.eval 0 len Z - star ψ ⬝ᵥ w‖ ≤ δ ∧
          ‖localEnergy spec ω 0 len Z - star w ⬝ᵥ (Hw - (ringGroundEnergy spec N hN g : ℂ) • w)‖ ≤ δ ∧
          ∀ lam : ℝ, |lam| ≤ R →
            ‖localResidualSq spec ω 0 len lam Z -
              star (Hw - ((ringGroundEnergy spec N hN g + lam : ℝ) : ℂ) • w) ⬝ᵥ
                (Hw - ((ringGroundEnergy spec N hN g + lam : ℝ) : ℂ) • w)‖ ≤ δ := by
  obtain ⟨K, B, hB, hobs⟩ :=
    Transfer.local_transfer_observables spec ω len b R hb hR
  obtain ⟨M₀, _hM₀, hwindow⟩ :=
    Transfer.ground_window_bounded spec ω hω huniq K B δ hB hδ
  refine ⟨M₀ + 3 * K + 2 * spec.r + 3, ?_⟩
  intro N hN o h hlo hhi g ψ hψ hground Z hZ
  have hKlo : K + spec.r ≤ o := by omega
  have hKhi : o + (2 * K + 1) + spec.r ≤ N := by omega
  have hwin : o - K + (2 * K + 1) ≤ N := by omega
  have hoff_lo : M₀ ≤ o - K := by omega
  have hoff_hi : o - K + (2 * K + 1) + M₀ ≤ N := by omega
  have hcompare :=
    hwindow N hN (o - K) hwin hoff_lo hoff_hi g ψ hψ hground
  rcases hobs N hN o h hKlo hKhi g ψ hground Z hZ with
    ⟨hnorm, hmean, henergy, hresidual⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨A, hA, hEq⟩ := hnorm
    rw [hEq]
    exact hcompare A hA
  · obtain ⟨A, hA, hEq⟩ := hmean
    rw [hEq]
    exact hcompare A hA
  · obtain ⟨A, hA, hEq⟩ := henergy
    rw [hEq]
    exact hcompare A hA
  · intro lam hlam
    obtain ⟨A, hA, hEq⟩ := hresidual lam hlam
    rw [hEq]
    exact hcompare A hA

end UniqueGroundState1DSpectralGap
