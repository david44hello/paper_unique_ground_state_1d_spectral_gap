-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Threshold.Agreement
public import UniqueGroundState1DSpectralGap.Threshold.Program
public import UniqueGroundState1DSpectralGap.Threshold.Theorem11

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open Search

/-! # Theorems 1.1 and 7.1 with computable procedures

A procedure is one computable function, fixed before the chain. At stage `t` it gets `d`, `r`, the tables of rational boxes for the entries
of the interaction with the precisions `2⁰, …, 2⁻ᵗ`, and the tolerance. So the entries come as an oracle: the procedure may ask for them to
any precision, and it gets nothing else. `none` means that it has not finished at this stage. -/

/-- Tarski's theorem gives a computable decision procedure for sentences. -/
theorem exists_computable_decider (tarski : TarskiTheorem) : ∃ rcf : RCFDecider, IsComputableRCFDecider rcf := by
  obtain ⟨f, hf, hdec⟩ := tarski
  exact ⟨⟨fun φ => f (codeRCFFormula φ), hdec⟩, f, hf, fun _ => rfl⟩

/-- The stage is the number of tables read, less one. -/
theorem length_tablesRead {d r : ℕ} (name : EntryName d r) (t : ℕ) : (tablesRead name t).length - 1 = t := by
  simp [tablesRead]

/-- The stage is a computable function of the input. -/
theorem computable_stage : Computable fun a : Input => a.1.2.length - 1 :=
  Primrec.nat_sub.to_comp.comp (Computable.list_length.comp (Computable.snd.comp Computable.fst)) (Computable.const 1)

/-- **Theorem 7.1 (effective size threshold, uniform in all on-site symmetry twists).** There is one computable procedure for all chains.
For every chain with a unique ground state, every name of its interaction and every rational `δ > 0` it stops with a number `n₀`, and for
every number `n₀` that it returns, `|γ_{n,g} - γ| < δ` on all rings of `n ≥ n₀` sites and for all on-site symmetries `g`. -/
theorem thm_7_1_computable (tarski : TarskiTheorem) (liZou : LiZouTheorem)
    (ukai : ∀ spec : SpinChainSpec, UkaiEntropyBound spec) :
    ∃ step : ((ℕ × ℕ) × List (List ℕ)) × ℕ → Option ℕ, Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec → ∀ (δ : ℚ), 0 < δ →
          (∃ t n₀ : ℕ, step (((spec.d, spec.r), tablesRead name t), codeRat δ) = some n₀) ∧
          ∀ t n₀ : ℕ, step (((spec.d, spec.r), tablesRead name t), codeRat δ) = some n₀ →
            ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < (δ : ℝ) := by
  obtain ⟨rcf, hrcf⟩ := exists_computable_decider tarski
  obtain ⟨T, hT, hagree⟩ := exists_tests isComputable_canonicalRCFEncoders hrcf
  refine ⟨fun a => sizeStep T a (a.1.2.length - 1), computable_sizeStep hT Computable.id computable_stage, ?_⟩
  intro spec name hname ω hω huniq δ hδ
  have hstep : ∀ t, sizeStep T (((spec.d, spec.r), tablesRead name t), codeRat δ) ((tablesRead name t).length - 1) =
      (buildUniformAlgorithms canonicalRCFEncoders rcf).computeThresholdStep spec.d spec.r name δ t := by
    intro t
    rw [length_tablesRead]
    exact sizeStep_eq hagree name δ hδ t
  simp only [hstep]
  exact thm_7_1_effective_size_threshold_of_cited rcf liZou ukai spec name hname ω hω huniq δ hδ

/-- **Theorem 1.1, computability of the gap.** There is one computable procedure for all chains. For every chain with a unique ground state,
every name of its interaction and every rational `δ > 0` it stops with a fraction `a / b`, and every fraction that it returns is within
`δ` of the gap `γ`. The case `γ = 0` is included. -/
theorem thm_1_1_gap_computable (tarski : TarskiTheorem) (liZou : LiZouTheorem)
    (ukai : ∀ spec : SpinChainSpec, UkaiEntropyBound spec) :
    ∃ step : ((ℕ × ℕ) × List (List ℕ)) × ℕ → Option (ℕ × ℕ), Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec → ∀ (δ : ℚ), 0 < δ →
          (∃ (t : ℕ) (q : ℕ × ℕ), step (((spec.d, spec.r), tablesRead name t), codeRat δ) = some q) ∧
          ∀ (t : ℕ) (q : ℕ × ℕ), step (((spec.d, spec.r), tablesRead name t), codeRat δ) = some q →
            0 < q.2 ∧ |(q.1 : ℝ) / (q.2 : ℝ) - bulkGap spec ω| < (δ : ℝ) := by
  obtain ⟨rcf, hrcf⟩ := exists_computable_decider tarski
  obtain ⟨T, hT, hagree⟩ := exists_tests isComputable_canonicalRCFEncoders hrcf
  refine ⟨fun a => gapStep T a (a.1.2.length - 1), computable_gapStep hT Computable.id computable_stage, ?_⟩
  intro spec name hname ω hω huniq δ hδ
  have hstep : ∀ t, (gapStep T (((spec.d, spec.r), tablesRead name t), codeRat δ) ((tablesRead name t).length - 1)).map ratio =
      (buildUniformAlgorithms canonicalRCFEncoders rcf).computeGapStep spec.d spec.r name δ t := by
    intro t
    rw [length_tablesRead]
    exact map_gapStep hagree name δ hδ t
  obtain ⟨⟨t, q, hq⟩, hright⟩ := thm_1_1_gap_computable_of_cited rcf liZou ukai spec name hname ω hω huniq δ hδ
  constructor
  · rw [← hstep t, Option.map_eq_some_iff] at hq
    obtain ⟨p, hp, -⟩ := hq
    exact ⟨t, p, hp⟩
  · intro t p hp
    refine ⟨gapStep_pos hagree hp, ?_⟩
    have := hright t (ratio p) (by rw [← hstep t]; exact congrArg (Option.map ratio) hp)
    simpa [ratio] using this

/-- The running lower bound is positive at some stage if and only if some positive rational is accepted. -/
theorem runningLower_pos_iff (alg : UniformAlgorithms) {d r : ℕ} (name : EntryName d r) :
    (∃ t : ℕ, 0 < alg.runningLower d r name t) ↔ ∃ h : ℚ, 0 < h ∧ ∃ t : ℕ, alg.lowerTest d r (name.box t) h t = true := by
  constructor
  · rintro ⟨t, ht⟩
    unfold UniformAlgorithms.runningLower at ht
    rcases foldl_max_eq_init_or_mem (List.range (t + 1)) (fun i => alg.lowerAcceptedBy d r name (posRatEnum i) t) posRatEnum 0
      with h0 | ⟨i, -, hacc, -⟩
    · rw [h0] at ht
      exact absurd ht (lt_irrefl _)
    · obtain ⟨u, -, hu⟩ := (lowerAcceptedBy_eq_true _ _ _ _ _ _).mp hacc
      exact ⟨posRatEnum i, posRatEnum_pos i, u, hu⟩
  · rintro ⟨h, hh, u, hu⟩
    obtain ⟨i, rfl⟩ := posRatEnum_surj hh
    refine ⟨max i u, hh.trans_le ?_⟩
    unfold UniformAlgorithms.runningLower
    exact foldl_max_mem_le _ _ _ 0 (List.mem_range.mpr (by omega))
      ((lowerAcceptedBy_eq_true _ _ _ _ _ _).mpr ⟨u, le_max_right _ _, hu⟩)

/-- **Theorem 1.1, the certificates are semidecidable.** There is one computable procedure for all chains. It accepts at some stage if and
only if the chain has a finite certificate at some positive rational. No outside result enters except Tarski's theorem. -/
theorem thm_1_1_certificate_semidecidable (tarski : TarskiTheorem) :
    ∃ step : (ℕ × ℕ) × List (List ℕ) → Bool, Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ((∃ t : ℕ, step ((spec.d, spec.r), tablesRead name t) = true) ↔ ∃ h : ℚ, 0 < h ∧ HasFiniteCertificate spec h) := by
  obtain ⟨rcf, hrcf⟩ := exists_computable_decider tarski
  obtain ⟨T, hT, hagree⟩ := exists_tests isComputable_canonicalRCFEncoders hrcf
  have hin : Computable fun a : (ℕ × ℕ) × List (List ℕ) => ((a, codeRat 0) : Input) :=
    Computable.pair Computable.id (Computable.const (codeRat 0))
  have ht : Computable fun a : (ℕ × ℕ) × List (List ℕ) => a.2.length - 1 := computable_stage.comp hin
  refine ⟨fun a => (low T (a, codeRat 0) (a.2.length - 1)).isSome, Primrec.option_isSome.to_comp.comp (computable_low hT hin ht), ?_⟩
  intro spec name hname
  have hiff : ∀ t, (low T (((spec.d, spec.r), tablesRead name t), codeRat 0) ((tablesRead name t).length - 1)).isSome = true ↔
      0 < (buildUniformAlgorithms canonicalRCFEncoders rcf).runningLower spec.d spec.r name t := by
    intro t
    rw [length_tablesRead, ← val_low hagree name 0 (le_refl t), val_pos_iff hagree]
    rfl
  simp only [hiff]
  rw [runningLower_pos_iff]
  exact exists_congr fun h => and_congr_right fun hh => canonical_realization_lower_iff rcf spec name hname h hh

/-- **Theorem 1.1, recognition.** There is one computable procedure for all chains. It accepts at some stage if and only if the chain has a
unique ground state with a positive gap. Nothing is promised about the chain. -/
theorem thm_1_1_recognition_computable (tarski : TarskiTheorem) (liZou : LiZouTheorem)
    (ukai : ∀ spec : SpinChainSpec, UkaiEntropyBound spec) :
    ∃ step : (ℕ × ℕ) × List (List ℕ) → Bool, Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ((∃ t : ℕ, step ((spec.d, spec.r), tablesRead name t) = true) ↔
          ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω) := by
  obtain ⟨step, hstep, hiff⟩ := thm_1_1_certificate_semidecidable tarski
  refine ⟨step, hstep, fun spec name hname => (hiff spec name hname).trans ?_⟩
  obtain ⟨h12, h23, h34⟩ := thm_1_1_equivalence_of_cited liZou spec (ukai spec)
  exact (h12.trans (h23.trans h34)).symm

/-- **Theorem 1.1 and Section 6, convergent lower bounds.** There is one computable function for all chains that gives a fraction at every
stage. The fractions never decrease. They converge to the gap `γ` of every chain with a unique ground state, also for `γ = 0`. If the
ground state is not unique, all of them are `0`. -/
theorem thm_1_1_lower_bounds_computable (tarski : TarskiTheorem) (liZou : LiZouTheorem)
    (ukai : ∀ spec : SpinChainSpec, UkaiEntropyBound spec) :
    ∃ step : (ℕ × ℕ) × List (List ℕ) → ℕ × ℕ, Computable step ∧ (∀ a, 0 < (step a).2) ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        let bound : ℕ → ℝ := fun t =>
          ((step ((spec.d, spec.r), tablesRead name t)).1 : ℝ) / ((step ((spec.d, spec.r), tablesRead name t)).2 : ℝ)
        Monotone bound ∧
        (∀ ω : InfiniteLineState spec.d, IsGroundState spec ω → HasUniqueGroundState spec →
          Filter.Tendsto bound Filter.atTop (nhds (bulkGap spec ω))) ∧
        (¬ HasUniqueGroundState spec → ∀ t : ℕ, bound t = 0) := by
  obtain ⟨rcf, hrcf⟩ := exists_computable_decider tarski
  obtain ⟨T, hT, hagree⟩ := exists_tests isComputable_canonicalRCFEncoders hrcf
  have hin : Computable fun a : (ℕ × ℕ) × List (List ℕ) => ((a, codeRat 0) : Input) :=
    Computable.pair Computable.id (Computable.const (codeRat 0))
  have ht : Computable fun a : (ℕ × ℕ) × List (List ℕ) => a.2.length - 1 := computable_stage.comp hin
  refine ⟨fun a => frac (low T (a, codeRat 0) (a.2.length - 1)), computable_frac (computable_low hT hin ht), fun _ => frac_pos _, ?_⟩
  intro spec name hname bound
  have hbound : bound = fun t => (((buildUniformAlgorithms canonicalRCFEncoders rcf).runningLower spec.d spec.r name t : ℚ) : ℝ) := by
    funext t
    have hval := val_low hagree name 0 (le_refl t)
    have hcast : ((val (low T (inputOf name t 0) t) : ℚ) : ℝ) =
        ((frac (low T (inputOf name t 0) t)).1 : ℝ) / ((frac (low T (inputOf name t 0) t)).2 : ℝ) := by
      simp [val, ratio]
    rw [← hval, hcast]
    simp only [bound, length_tablesRead]
    rfl
  obtain ⟨-, hmono, hlim, hzero⟩ := thm_1_1_semidecidable_of_cited rcf liZou ukai spec name hname
  rw [hbound]
  exact ⟨fun t₁ t₂ hle => Rat.cast_le.mpr (hmono t₁ t₂ hle), hlim, fun hnot t => by simp [hzero hnot t]⟩

/-- Half of a positive rational, from its code, as a fraction. -/
def halfFrac (c : ℕ) : ℕ × ℕ := (c.unpair.1 / 2, 2 * c.unpair.2)

theorem halfFrac_codeRat {h : ℚ} (hh : 0 < h) : 0 < (halfFrac (codeRat h)).2 ∧ ratio (halfFrac (codeRat h)) = h / 2 := by
  have hnum : h.num = (h.num.toNat : ℤ) := (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hh.le)).symm
  have hcode : (codeRat h).unpair = (2 * h.num.toNat, h.den) := by
    unfold codeRat
    rw [Nat.unpair_pair, hnum, encode_natCast, Int.toNat_natCast]
  have hh' : h = (h.num.toNat : ℚ) / (h.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den h, hnum]
    push_cast
    rfl
  have hkey : ∀ N D : ℕ, ratio (N, 2 * D) = (N : ℚ) / (D : ℚ) / 2 := by
    intro N D
    unfold ratio
    push_cast
    rw [div_div, mul_comm]
  unfold halfFrac
  rw [hcode, Nat.mul_div_cancel_left _ Nat.zero_lt_two]
  exact ⟨Nat.mul_pos Nat.two_pos h.den_pos, (hkey _ _).trans (by rw [← hh'])⟩

theorem primrec_halfFrac : Primrec halfFrac :=
  Primrec.pair (Primrec.nat_div.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.unpair))

/-- **Section 6, the decision under a promise.** There is one computable procedure for all chains. If the ground state is unique and either
`γ = 0` or `γ ≥ h`, it stops, and its answer is `true` if and only if `γ ≥ h`. -/
theorem sec_6_promise_decision_computable (tarski : TarskiTheorem) (liZou : LiZouTheorem)
    (ukai : ∀ spec : SpinChainSpec, UkaiEntropyBound spec) :
    ∃ step : ((ℕ × ℕ) × List (List ℕ)) × ℕ → Option Bool, Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec →
          ∀ (h : ℚ), 0 < h → (bulkGap spec ω = 0 ∨ (h : ℝ) ≤ bulkGap spec ω) →
            (∃ (t : ℕ) (b : Bool), step (((spec.d, spec.r), tablesRead name t), codeRat h) = some b) ∧
            ∀ (t : ℕ) (b : Bool), step (((spec.d, spec.r), tablesRead name t), codeRat h) = some b →
              (b = true ↔ (h : ℝ) ≤ bulkGap spec ω) ∧ (b = false ↔ bulkGap spec ω = 0) := by
  obtain ⟨step, hstep, hright⟩ := thm_1_1_gap_computable tarski liZou ukai
  have hhalf : Computable fun a : Input => halfFrac a.2 := primrec_halfFrac.to_comp.comp Computable.snd
  refine ⟨fun a => (step (a.1, codeFrac (halfFrac a.2))).map fun q => !lessB q (halfFrac a.2), ?_, ?_⟩
  · refine Computable.option_map (hstep.comp (Computable.pair Computable.fst (primrec_codeFrac.to_comp.comp hhalf))) ?_
    exact Primrec.not.to_comp.comp (primrec_lessB.to_comp.comp Computable.snd (hhalf.comp Computable.fst))
  intro spec name hname ω hω huniq h hh hprom
  obtain ⟨hpos, hratio⟩ := halfFrac_codeRat hh
  have hcode : codeFrac (halfFrac (codeRat h)) = codeRat (h / 2) := by rw [← codeRat_ratio _ hpos, hratio]
  obtain ⟨⟨t, q, hq⟩, hval⟩ := hright spec name hname ω hω huniq (h / 2) (half_pos hh)
  have hhr : (0 : ℝ) < h := Rat.cast_pos.mpr hh
  simp only [hcode]
  refine ⟨⟨t, _, by rw [hq]; rfl⟩, fun u b hb => ?_⟩
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨hp0, hdist⟩ := hval u p hp
  have hless : lessB p (halfFrac (codeRat h)) = true ↔ (p.1 : ℝ) / (p.2 : ℝ) < (h : ℝ) / 2 := by
    rw [lessB_iff hp0 hpos, hratio]
    have hcast : ((ratio p : ℚ) : ℝ) = (p.1 : ℝ) / (p.2 : ℝ) := by simp [ratio]
    rw [← hcast]
    constructor
    · intro hlt; exact_mod_cast hlt
    · intro hlt; exact_mod_cast hlt
  have habs := abs_lt.mp hdist
  push_cast at habs
  rcases hprom with h0 | hge
  · have htrue : lessB p (halfFrac (codeRat h)) = true := hless.mpr (by linarith)
    rw [htrue]
    exact ⟨⟨fun hf => absurd hf (by decide), fun hle => by linarith⟩, ⟨fun _ => h0, fun _ => rfl⟩⟩
  · have hfalse : lessB p (halfFrac (codeRat h)) = false := Bool.eq_false_iff.mpr fun hc => by have := hless.mp hc; linarith
    rw [hfalse]
    exact ⟨⟨fun _ => hge, fun _ => rfl⟩, ⟨fun hf => absurd hf (by decide), fun h0 => by linarith⟩⟩

/-! ### The entries given by a program

The tables are now the values of a partial recursive function with code `c`: its value at `m` is the code of the table of precision `2⁻ᵐ`. -/

/-- **Theorem 7.1 for a computable interaction.** There is one partial recursive function that takes `d`, `r`, a program for the entries of
the interaction and `δ`, and returns `n₀`. -/
theorem thm_7_1_program (tarski : TarskiTheorem) (liZou : LiZouTheorem)
    (ukai : ∀ spec : SpinChainSpec, UkaiEntropyBound spec) :
    ∃ F : ((ℕ × ℕ) × Nat.Partrec.Code) × ℕ →. ℕ, Partrec F ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ c : Nat.Partrec.Code, (∀ m, c.eval m = Part.some (Encodable.encode (codeBoxTable spec.d spec.r (name.box m)))) →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec → ∀ (δ : ℚ), 0 < δ →
          ∃ n₀ : ℕ, F (((spec.d, spec.r), c), codeRat δ) = Part.some n₀ ∧
            ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < (δ : ℝ) := by
  obtain ⟨step, hstep, hright⟩ := thm_7_1_computable tarski liZou ukai
  obtain ⟨F, hF, hprog⟩ := exists_program hstep
  refine ⟨F, hF, fun spec name hname c hc ω hω huniq δ hδ => ?_⟩
  obtain ⟨hstop, hval⟩ := hright spec name hname ω hω huniq δ hδ
  obtain ⟨hsound, hdom⟩ := hprog (spec.d, spec.r) c (fun m => codeBoxTable spec.d spec.r (name.box m)) (codeRat δ) hc
  obtain ⟨n₀, hn₀⟩ := Part.dom_iff_mem.mp (hdom hstop)
  obtain ⟨t, ht⟩ := hsound n₀ hn₀
  exact ⟨n₀, Part.eq_some_iff.mpr hn₀, hval t n₀ ht⟩

/-- **Theorem 1.1, computability of the gap for a computable interaction.** There is one partial recursive function that takes `d`, `r`, a
program for the entries of the interaction and `δ`, and returns a fraction within `δ` of the gap. -/
theorem thm_1_1_gap_program (tarski : TarskiTheorem) (liZou : LiZouTheorem)
    (ukai : ∀ spec : SpinChainSpec, UkaiEntropyBound spec) :
    ∃ F : ((ℕ × ℕ) × Nat.Partrec.Code) × ℕ →. ℕ × ℕ, Partrec F ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ c : Nat.Partrec.Code, (∀ m, c.eval m = Part.some (Encodable.encode (codeBoxTable spec.d spec.r (name.box m)))) →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec → ∀ (δ : ℚ), 0 < δ →
          ∃ q : ℕ × ℕ, F (((spec.d, spec.r), c), codeRat δ) = Part.some q ∧
            0 < q.2 ∧ |(q.1 : ℝ) / (q.2 : ℝ) - bulkGap spec ω| < (δ : ℝ) := by
  obtain ⟨step, hstep, hright⟩ := thm_1_1_gap_computable tarski liZou ukai
  obtain ⟨F, hF, hprog⟩ := exists_program hstep
  refine ⟨F, hF, fun spec name hname c hc ω hω huniq δ hδ => ?_⟩
  obtain ⟨hstop, hval⟩ := hright spec name hname ω hω huniq δ hδ
  obtain ⟨hsound, hdom⟩ := hprog (spec.d, spec.r) c (fun m => codeBoxTable spec.d spec.r (name.box m)) (codeRat δ) hc
  obtain ⟨q, hq⟩ := Part.dom_iff_mem.mp (hdom hstop)
  obtain ⟨t, ht⟩ := hsound q hq
  exact ⟨q, Part.eq_some_iff.mpr hq, hval t q ht⟩

end UniqueGroundState1DSpectralGap
