-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec8_Heisenberg
public import UniqueGroundState1DSpectralGap.Threshold.Computable

@[expose] public section

namespace UniqueGroundState1DSpectralGap

/-! # Section 8: the spin-one Heisenberg antiferromagnet -/

/-- A program that prints the table of the Heisenberg interaction. The entries are integers, so the table is the same for every
precision. -/
theorem exists_heisenberg_program : ∃ c : Nat.Partrec.Code, ∀ m, c.eval m =
    Part.some (Encodable.encode (codeBoxTable spinOneHeisenberg.d spinOneHeisenberg.r (spinOneHeisenbergName.box m))) :=
  ⟨Nat.Partrec.Code.const (Encodable.encode (codeBoxTable 3 2 (spinOneHeisenbergName.box 0))),
    fun m => Nat.Partrec.Code.eval_const _ m⟩

/-- **Section 8, the spin-one Heisenberg antiferromagnet** `∑ₓ Sₓ · Sₓ₊₁`. The infinite line has exactly one ground state among all states,
translation invariant or not. Its gap `γ` is at least `(log 20) / 784`. The first spacings of the rings converge to `γ`, uniformly in the
twist by any on-site symmetry, in particular by any rotation (`spinOne_rotation_preserves_heisenberg`), and the ground level of every long
ring is simple, also for odd length. A program computes `γ` to any accuracy `δ`, and another one computes a length from which on all
spacings are within `δ` of `γ`.
The four theorems of others are hypotheses. -/
theorem thm_8_1_spin_one_heisenberg_of_cited (oai : OpenAITheorem) (tarski : TarskiTheorem) (liZou : LiZouTheorem)
    (ukai : ∀ spec : SpinChainSpec, UkaiEntropyBound spec) :
    ∃ ω : InfiniteLineState spinOneHeisenberg.d,
      IsGroundState spinOneHeisenberg ω ∧ HasUniqueGroundState spinOneHeisenberg ∧
      Real.log 20 / 784 ≤ bulkGap spinOneHeisenberg ω ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spinOneHeisenberg,
        |ringGap spinOneHeisenberg n hn g - bulkGap spinOneHeisenberg ω| < ε) ∧
      (∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spinOneHeisenberg, 0 < ringGap spinOneHeisenberg n hn g) ∧
      (∃ F : ℕ →. ℕ × ℕ, Partrec F ∧ ∀ δ : ℚ, 0 < δ → ∃ q : ℕ × ℕ, F (codeRat δ) = Part.some q ∧
        0 < q.2 ∧ |(q.1 : ℝ) / (q.2 : ℝ) - bulkGap spinOneHeisenberg ω| < (δ : ℝ)) ∧
      (∃ F : ℕ →. ℕ, Partrec F ∧ ∀ δ : ℚ, 0 < δ → ∃ n₀ : ℕ, F (codeRat δ) = Part.some n₀ ∧
        ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spinOneHeisenberg,
          |ringGap spinOneHeisenberg n hn g - bulkGap spinOneHeisenberg ω| < (δ : ℝ)) := by
  obtain ⟨ω, hω, huniq, hgap⟩ := prop_2_1_periodic_to_uniqueness_of_cited liZou spinOneHeisenberg 2 (by norm_num)
    (Real.log 20 / 784) log_twenty_div_784_pos ⟨1152, fun n hn hle => le_of_lt (oai n hn (by omega))⟩
  obtain ⟨hconv, hsimple, -, -⟩ := thm_3_1_twisted_ring_convergence spinOneHeisenberg (ukai _) ω hω huniq
    (log_twenty_div_784_pos.trans_le hgap)
  obtain ⟨c, hc⟩ := exists_heisenberg_program
  have hin : Computable fun x : ℕ => (((spinOneHeisenberg.d, spinOneHeisenberg.r), c), x) :=
    Computable.pair (Computable.const _) Computable.id
  refine ⟨ω, hω, huniq, hgap, hconv, hsimple, ?_, ?_⟩
  · obtain ⟨F, hF, hval⟩ := thm_1_1_gap_program tarski liZou ukai
    exact ⟨fun x => F (((spinOneHeisenberg.d, spinOneHeisenberg.r), c), x), hF.comp hin, fun δ hδ =>
      hval spinOneHeisenberg spinOneHeisenbergName spinOneHeisenberg_namesInteraction c hc ω hω huniq δ hδ⟩
  · obtain ⟨F, hF, hval⟩ := thm_7_1_program tarski liZou ukai
    exact ⟨fun x => F (((spinOneHeisenberg.d, spinOneHeisenberg.r), c), x), hF.comp hin, fun δ hδ =>
      hval spinOneHeisenberg spinOneHeisenbergName spinOneHeisenberg_namesInteraction c hc ω hω huniq δ hδ⟩

end UniqueGroundState1DSpectralGap
