-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec3_ReconnectionMath
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerBridge

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-!
Proves shifted-offset admissibility for two-vector compressions from eigenvector covariance.
The main result is `twoVecCompressionChoi_shift_admissible`.
-/

/-! ### Part 1: Centered Subwindow Restriction Monotonicity (`m₂ ≤ m`, `δ := 2 * (m - m₂)`) -/

/-- **Shifted-Offset `AdmissibleNu` via `T_g`-Covariance of Joint Eigenvectors:**
If `ψ` are orthonormal `T_g`-eigenvectors (`T_g *ᵥ ψ i = lamT i • ψ i`, `‖lamT i‖ = 1`) and
`twoVecCompressionChoi 0 _ ψ` satisfies `AdmissibleNu`, then `twoVecCompressionChoi off _ ψ`
at any offset `off + len ≤ n` also satisfies `AdmissibleNu`. -/
theorem twoVecCompressionChoi_shift_admissible (spec : SpinChainSpec)
    (m n off : ℕ) (hrm : spec.r ≤ m) (hn1 : 1 ≤ n)
    (h0 : 0 + (m + (2 * m + 1) + m) ≤ n)
    (hoff : off + (m + (2 * m + 1) + m) ≤ n)
    (g : OnSiteSymmetry spec) (l : ℝ)
    (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ) (lamT : Fin 2 → ℂ)
    (hortho : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hψ_T : ∀ i, twistedShiftUnitary spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ i =
      lamT i • ψ i)
    (hlam_1 : ∀ i, ‖lamT i‖ = 1)
    (hadm0 : AdmissibleNu spec.d spec.r m spec.hr hrm spec.p l (twoVecCompressionChoi 0 h0 ψ)) :
    AdmissibleNu spec.d spec.r m spec.hr hrm spec.p l (twoVecCompressionChoi off hoff ψ) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hT_unit := twistedShiftUnitary_unitary spec n hn0 g
  refine ⟨twoVecCompressionChoi_isUCPChoi off hoff hortho, fun i C_T hC_T => ?_⟩
  let Δ := extendChannelId C_T (meetingHamOnI spec.d spec.r m spec.hr hrm spec.p) -
      meetingHamOnI spec.d spec.r m spec.hr hrm spec.p
  have hdiag_eq :
      applyUCPChoi (twoVecCompressionChoi off hoff ψ) Δ i i =
      applyUCPChoi (twoVecCompressionChoi 0 h0 ψ) Δ i i := by
    rw [applyUCPChoi_twoVecCompressionChoi, applyUCPChoi_twoVecCompressionChoi]
    have hconj := twistedShiftUnitary_pow_conj_embedRingWindow spec hn0 g 0 off (by omega) Δ
    have hTpow : ∀ k : ℕ, (twistedShiftUnitary spec n hn0 g ^ k)ᴴ *ᵥ ψ i = (star (lamT i) ^ k) • ψ i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : (twistedShiftUnitary spec n hn0 g)ᴴ *ᵥ ψ i = star (lamT i) • ψ i := by
          have ha := congrArg (fun v => (twistedShiftUnitary spec n hn0 g)ᴴ *ᵥ v) (hψ_T i)
          rw [Matrix.mulVec_mulVec, hT_unit.2, Matrix.one_mulVec, Matrix.mulVec_smul] at ha
          have hb := congrArg (fun v => star (lamT i) • v) ha.symm
          have hl2 : star (lamT i) * lamT i = 1 := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hlam_1 i]; simp
          rw [smul_smul, hl2, one_smul] at hb; exact hb
        rw [pow_succ', Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul,
          ih, smul_smul, pow_succ']
    have hnorm_pow : star (star (lamT i) ^ off) * (star (lamT i) ^ off) = 1 := by
      rw [star_pow, star_star, ← mul_pow, Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, hlam_1 i]; simp
    have hemb : embedRingWindow off hoff Δ = embedRingWindow (0 + off) (by omega) Δ := by
      ext σ τ; simp [embedRingWindow]
    calc star (ψ i) ⬝ᵥ (embedRingWindow off hoff Δ *ᵥ ψ i)
        = star (ψ i) ⬝ᵥ (((twistedShiftUnitary spec n hn0 g ^ off) *
            embedRingWindow 0 h0 Δ * (twistedShiftUnitary spec n hn0 g ^ off)ᴴ) *ᵥ ψ i) := by
            rw [hemb, hconj]
      _ = star ((twistedShiftUnitary spec n hn0 g ^ off)ᴴ *ᵥ ψ i) ⬝ᵥ
            (embedRingWindow 0 h0 Δ *ᵥ ((twistedShiftUnitary spec n hn0 g ^ off)ᴴ *ᵥ ψ i)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            congr 1; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      _ = (star (star (lamT i) ^ off) * (star (lamT i) ^ off)) *
            (star (ψ i) ⬝ᵥ (embedRingWindow 0 h0 Δ *ᵥ ψ i)) := by
            rw [hTpow, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, smul_eq_mul]; ring
      _ = star (ψ i) ⬝ᵥ (embedRingWindow 0 h0 Δ *ᵥ ψ i) := by rw [hnorm_pow, one_mul]
  rw [hdiag_eq]
  exact hadm0.2 i C_T hC_T

end UniqueGroundState1DSpectralGap
