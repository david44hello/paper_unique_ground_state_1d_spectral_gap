-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Paper.Definitions
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Concrete finite-volume twisted ring Hamiltonians and spectra -/

/-- Nonnegativity of the first spectral spacing `γ_{n,g} ≥ 0`. -/
theorem ringGap_nonneg (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n)
    (g : OnSiteSymmetry spec) : 0 ≤ ringGap spec n hn g := by
  unfold ringGap ringSecondEnergy ringGroundEnergy
  have hle :
      (⟨Fintype.card (Fin n → Fin spec.d) - 2,
        Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_ringConfig spec n hn))
          (Nat.succ_pos 1)⟩ : Fin (Fintype.card (Fin n → Fin spec.d))) ≤
      ⟨Fintype.card (Fin n → Fin spec.d) - 1,
        Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_ringConfig spec n hn))
          Nat.zero_lt_one⟩ := by
    exact Nat.sub_le_sub_left (Nat.le_succ 1) _
  exact sub_nonneg.mpr
    ((ringHamiltonian_isHermitian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g).eigenvalues₀_antitone hle)

end UniqueGroundState1DSpectralGap
