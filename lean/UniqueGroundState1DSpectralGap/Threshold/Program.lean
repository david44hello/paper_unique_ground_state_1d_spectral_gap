-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Threshold.Search
public import Mathlib.Computability.PartrecCode

@[expose] public section

namespace UniqueGroundState1DSpectralGap.Search

open Nat.Partrec (Code)

/-! # From an oracle for the entries to a program for the entries

A step function reads a list of tables. If the tables are given by a program, that is, by a code `c` of a partial recursive function whose
value at `m` is the code of the table of precision `2⁻ᵐ`, then one partial recursive function runs the program and the steps. -/

/-- The first `n` tables, if the program `c` delivers them within `k` steps. -/
def runTables (k : ℕ) (c : Code) (n : ℕ) : Option (List (List ℕ)) :=
  (List.range n).foldl (fun o m => o.bind fun l => ((Code.evaln k c m).bind fun x => (Encodable.decode x : Option (List ℕ))).map
    fun T => l ++ [T]) (some [])

theorem runTables_succ (k : ℕ) (c : Code) (n : ℕ) : runTables k c (n + 1) = (runTables k c n).bind fun l =>
    ((Code.evaln k c n).bind fun x => (Encodable.decode x : Option (List ℕ))).map fun T => l ++ [T] := by
  unfold runTables
  rw [List.range_succ, List.foldl_append]
  rfl

theorem runTables_sound {c : Code} {tab : ℕ → List ℕ} (hc : ∀ m, c.eval m = Part.some (Encodable.encode (tab m))) {k n : ℕ}
    {l : List (List ℕ)} (hl : runTables k c n = some l) : l = (List.range n).map tab := by
  induction n generalizing l with
  | zero => exact (Option.some.inj hl).symm
  | succ n ih =>
    rw [runTables_succ, Option.bind_eq_some_iff] at hl
    obtain ⟨l', hl', hmap⟩ := hl
    rw [Option.map_eq_some_iff] at hmap
    obtain ⟨T, hT, rfl⟩ := hmap
    rw [Option.bind_eq_some_iff] at hT
    obtain ⟨x, hx, hdec⟩ := hT
    have hval : x = Encodable.encode (tab n) := by
      have := Code.evaln_sound (Option.mem_def.mpr hx)
      rw [hc n] at this
      exact Part.mem_some_iff.mp this
    rw [hval, Encodable.encodek] at hdec
    rw [ih hl', ← Option.some.inj hdec, List.range_succ, List.map_append]
    rfl

theorem runTables_mono {c : Code} {k k' n : ℕ} (hk : k ≤ k') {l : List (List ℕ)} (hl : runTables k c n = some l) :
    runTables k' c n = some l := by
  induction n generalizing l with
  | zero => exact hl
  | succ n ih =>
    rw [runTables_succ, Option.bind_eq_some_iff] at hl ⊢
    obtain ⟨l', hl', hmap⟩ := hl
    refine ⟨l', ih hl', ?_⟩
    rw [Option.map_eq_some_iff] at hmap ⊢
    obtain ⟨T, hT, rfl⟩ := hmap
    refine ⟨T, ?_, rfl⟩
    rw [Option.bind_eq_some_iff] at hT ⊢
    obtain ⟨x, hx, hdec⟩ := hT
    exact ⟨x, Code.evaln_mono hk hx, hdec⟩

theorem runTables_complete {c : Code} {tab : ℕ → List ℕ} (hc : ∀ m, c.eval m = Part.some (Encodable.encode (tab m))) (n : ℕ) :
    ∃ k, runTables k c n = some ((List.range n).map tab) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨k₁, hk₁⟩ := ih
    obtain ⟨k₂, hk₂⟩ := Code.evaln_complete.mp (show Encodable.encode (tab n) ∈ c.eval n by rw [hc n]; exact Part.mem_some _)
    refine ⟨max k₁ k₂, ?_⟩
    rw [runTables_succ, runTables_mono (le_max_left k₁ k₂) hk₁, Option.mem_def.mp (Code.evaln_mono (le_max_right k₁ k₂) hk₂),
      List.range_succ, List.map_append]
    simp only [Option.bind_some, Encodable.encodek, Option.map_some]
    rfl

theorem computable_runTables {α : Type*} [Primcodable α] {k n : α → ℕ} {c : α → Code} (hk : Computable k) (hc : Computable c)
    (hn : Computable n) : Computable fun a => runTables (k a) (c a) (n a) := by
  refine computable_foldl_range (g := fun a o m => o.bind fun l => ((Code.evaln (k a) (c a) m).bind fun x =>
    (Encodable.decode x : Option (List ℕ))).map fun T => l ++ [T]) (z := fun _ => some []) hn (Computable.const (some [])) ?_
  refine Computable.option_bind (Computable.snd.comp Computable.fst) ?_
  have ha : Computable fun p : ((α × Option (List (List ℕ))) × ℕ) × List (List ℕ) => p.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  refine Computable.option_map (Computable.option_bind (Code.primrec_evaln.to_comp.comp
    (Computable.pair (Computable.pair (hk.comp ha) (hc.comp ha)) (Computable.snd.comp Computable.fst)))
    (Computable.decode.comp Computable.snd)) ?_
  exact Computable.list_concat.comp (Computable.snd.comp Computable.fst) Computable.snd

/-- **From an oracle to a program.** A computable step function becomes one partial recursive function of `d`, `r`, the program for the
tables, and the tolerance. It returns only values that some step returns, and it stops if some step returns a value. -/
theorem exists_program {σ : Type*} [Primcodable σ] {step : ((ℕ × ℕ) × List (List ℕ)) × ℕ → Option σ} (hstep : Computable step) :
    ∃ F : ((ℕ × ℕ) × Code) × ℕ →. σ, Partrec F ∧
      ∀ (dr : ℕ × ℕ) (c : Code) (tab : ℕ → List ℕ) (δ : ℕ), (∀ m, c.eval m = Part.some (Encodable.encode (tab m))) →
        (∀ x ∈ F ((dr, c), δ), ∃ t, step ((dr, (List.range (t + 1)).map tab), δ) = some x) ∧
        ((∃ t x, step ((dr, (List.range (t + 1)).map tab), δ) = some x) → (F ((dr, c), δ)).Dom) := by
  let g : ((ℕ × ℕ) × Code) × ℕ → ℕ → Option σ := fun a j =>
    (runTables j.unpair.1 a.1.2 (j.unpair.2 + 1)).bind fun l => step ((a.1.1, l), a.2)
  have hg : Computable₂ g := by
    have hj : Computable fun p : (((ℕ × ℕ) × Code) × ℕ) × ℕ => p.2.unpair := Computable.unpair.comp Computable.snd
    refine Computable.option_bind (computable_runTables (Computable.fst.comp hj)
      (Computable.snd.comp (Computable.fst.comp Computable.fst)) (Computable.succ.comp (Computable.snd.comp hj))) ?_
    exact hstep.comp (Computable.pair (Computable.pair
      (Computable.fst.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))) Computable.snd)
      (Computable.snd.comp (Computable.fst.comp Computable.fst)))
  refine ⟨fun a => Nat.rfindOpt (g a), Partrec.rfindOpt hg, fun dr c tab δ hc => ⟨fun x hx => ?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := Nat.rfindOpt_spec hx
    obtain ⟨l, hl, hval⟩ := Option.bind_eq_some_iff.mp (Option.mem_def.mp hj)
    exact ⟨j.unpair.2, by rw [← runTables_sound hc hl]; exact hval⟩
  · rintro ⟨t, x, hx⟩
    obtain ⟨k, hk⟩ := runTables_complete hc (t + 1)
    refine Nat.rfindOpt_dom.mpr ⟨Nat.pair k t, x, ?_⟩
    rw [Option.mem_def]
    simp only [g, Nat.unpair_pair, hk, Option.bind_some]
    exact hx

end UniqueGroundState1DSpectralGap.Search
