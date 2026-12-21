-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.ExternalInputs

@[expose] public section

/-!
# Section 5: Seam-Free Alignment, Light-Cone Propagation, and Exact Window Compression

Pure Mathlib proof (0 external inputs) of the finite-dimensional Section 5 alignment and
window-compression identities (TeX lines 960–986) for any `circ : UnroundedPeriodicCircuit spec`:

1. **General Ring Gate Layers & Light-Cone Propagation (`SupportedOn`):**
   For any finite-depth ring unitary `V` built from layers of pairwise-disjoint unitary gates
   (`RingGateLayer`), conjugating an operator supported on a site set `A : Finset (Fin L)`
   depends ONLY on the gates intersecting `A` and expands the support to `A` union the arcs of
   those intersecting gates.
2. **Off-Window Vanishing After Centering (`centered_submatrix_eq_zero_of_disjoint`):**
   If an operator `B` on the `L`-site doubled ring is supported strictly outside the aligned
   `m`-block window `W = [w0 * b, (w0 + m) * b)`, then after centering by its vacuum expectation
   `B - B vac vac • 1`, its vacuum-padded window compression `(B - B vac vac • 1).submatrix J J`
   is identically `0`.
3. **Exact Window Compression Recovery (`seamFree_window_compression_eq_windowOp`,
   `seamFree_window_compression_4m10`, `periodic_window_compression_eq_windowOp`):**
   On a doubled ring of `L = circ.b * Lblocks` sites (`m + 2 ≤ Lblocks`, including
   `Lblocks = 4 * m + 10`) with aligned window `W = [w0 * b, (w0 + m) * b)` (`1 ≤ w0`,
   `w0 + m + 1 ≤ Lblocks`), whenever each layer of the ring unitary `V` agrees with
   `circ.layers` on every gate intersecting the `b`-neighborhood `[(w0 - 1) * b, (w0 + m + 1) * b)`
   of `W` (allowing completely arbitrary seam gates outside that neighborhood), the `J`-compression
   of the sum of all `L` centered truncated terms
   `∑ z : Fin L, (B_z - B_z vac vac • 1)` equals **EXACTLY**
   `windowOp hD m hm (computedUnroundedEdgeMatrix spec circ)` — recovering all `m - 1` interior
   two-block edges AND both partial edges `leftVacuumCompress` (`l(a₀)_0`) and
   `rightVacuumCompress` (`r(a₀)_{m-1}`).
-/

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Basic `embedOnRing` Algebra and `SupportedOn` -/

private theorem ringSite_injective_sf {n len : ℕ} (hn : 0 < n) (hlen : len ≤ n) (x : Fin n) :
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

private theorem embedOnRing_one_sf {d r n : ℕ} (hn : 0 < n) (x : Fin n) :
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
      · push_neg at hk; exact h1 k hk
    · rfl
    · rfl

private theorem embedOnRing_conjTranspose_sf {d r n : ℕ} (hn : 0 < n) (x : Fin n)
    (A : LocalObs d r) :
    (embedOnRing hn x A)ᴴ = embedOnRing hn x Aᴴ := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, embedOnRing]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun k hk => (h1 k hk).symm) h2
  · exact absurd (fun k hk => (h2 k hk).symm) h1
  · exact star_zero ℂ

private theorem embedOnRing_sum_sf {d r n : ℕ} {α : Type*} (hn : 0 < n) (x : Fin n)
    (s : Finset α) (f : α → LocalObs d r) :
    embedOnRing hn x (∑ a ∈ s, f a) = ∑ a ∈ s, embedOnRing hn x (f a) := by
  ext σ τ
  simp only [Matrix.sum_apply, embedOnRing]
  split_ifs with h
  · rfl
  · simp

private theorem embedOnRing_sub_sf {d r n : ℕ} (hn : 0 < n) (x : Fin n)
    (A B : LocalObs d r) :
    embedOnRing hn x (A - B) = embedOnRing hn x A - embedOnRing hn x B := by
  ext σ τ
  simp only [Matrix.sub_apply, embedOnRing]
  split_ifs with h
  · rfl
  · simp

private theorem embedOnRing_smul_sf {d r n : ℕ} (hn : 0 < n) (x : Fin n)
    (c : ℂ) (A : LocalObs d r) :
    embedOnRing hn x (c • A) = c • embedOnRing hn x A := by
  ext σ τ
  simp only [Matrix.smul_apply, smul_eq_mul, embedOnRing]
  split_ifs with h
  · rfl
  · simp

private theorem embedOnRing_mul_sf {d r n : ℕ} (hn : 0 < n) (hr : r ≤ n) (x : Fin n)
    (A B : LocalObs d r) :
    embedOnRing hn x A * embedOnRing hn x B = embedOnRing hn x (A * B) := by
  have hinj := ringSite_injective_sf hn hr x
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
      · push_neg at hk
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

private theorem embedOnRing_subinterval_sf {d len W n : ℕ} (hn : 0 < n)
    (hW : W ≤ n) (base offset : ℕ) (hoff : offset + len ≤ W) (A : LocalObs d len) :
    embedOnRing hn ⟨base % n, Nat.mod_lt _ hn⟩ (embedSubinterval offset hoff A) =
      embedOnRing hn ⟨(base + offset) % n, Nat.mod_lt _ hn⟩ A := by
  have hsite : ∀ j : Fin len,
      ringSite n hn ⟨base % n, Nat.mod_lt _ hn⟩ (offset + j.val) =
      ringSite n hn ⟨(base + offset) % n, Nat.mod_lt _ hn⟩ j.val := by
    intro j; apply Fin.ext; simp only [ringSite, Nat.mod_add_mod, Nat.add_assoc]
  have hinjW := ringSite_injective_sf hn hW ⟨base % n, Nat.mod_lt _ hn⟩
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

/-- Exact matrix-level support predicate on an `n`-site ring: `B` acts nontrivially only on `S`
(i.e. `B = A_S ⊗ I_{Sᶜ}` as an operator on `(Fin n → Fin d) → ℂ`). -/
def SupportedOn {d n : ℕ} (S : Finset (Fin n)) (B : LocalObs d n) : Prop :=
  (∀ σ τ : Fin n → Fin d, (∃ k : Fin n, k ∉ S ∧ σ k ≠ τ k) → B σ τ = 0) ∧
  (∀ σ τ σ' τ' : Fin n → Fin d,
    (∀ k ∈ S, σ k = σ' k ∧ τ k = τ' k) →
    (∀ k : Fin n, k ∉ S → σ k = τ k ∧ σ' k = τ' k) →
    B σ τ = B σ' τ')

theorem supportedOn_mono {d n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T) {B : LocalObs d n}
    (hB : SupportedOn S B) : SupportedOn T B := by
  refine ⟨fun σ τ ⟨k, hkT, hne⟩ => hB.1 σ τ ⟨k, fun hkS => hkT (hST hkS), hne⟩, ?_⟩
  intro σ τ σ' τ' hT hOut
  by_cases hS : ∀ k : Fin n, k ∉ S → σ k = τ k ∧ σ' k = τ' k
  · exact hB.2 σ τ σ' τ' (fun k hkS => hT k (hST hkS)) hS
  · push_neg at hS
    obtain ⟨k, hkS, hkdiff⟩ := hS
    have hkT : k ∈ T := by
      by_contra hnot; exact (hkdiff (hOut k hnot).1) (hOut k hnot).2
    have hkeq := hT k hkT
    by_cases hst : σ k = τ k
    · exfalso; exact hkdiff hst (hkeq.1.symm.trans (hst.trans hkeq.2))
    · have hst' : σ' k ≠ τ' k := fun h => hst (hkeq.1.trans (h.trans hkeq.2.symm))
      rw [hB.1 σ τ ⟨k, hkS, hst⟩, hB.1 σ' τ' ⟨k, hkS, hst'⟩]

theorem supportedOn_one {d n : ℕ} (S : Finset (Fin n)) :
    SupportedOn S (1 : LocalObs d n) := by
  refine ⟨fun σ τ ⟨k, _, hne⟩ => by
    rw [Matrix.one_apply_ne (fun h => hne (congrFun h k))], ?_⟩
  intro σ τ σ' τ' hS hOut
  have hiff : σ = τ ↔ σ' = τ' := by
    constructor <;> intro h <;> funext k
    · by_cases hk : k ∈ S
      · exact (hS k hk).1.symm.trans ((congrFun h k).trans (hS k hk).2)
      · exact (hOut k hk).2
    · by_cases hk : k ∈ S
      · exact (hS k hk).1.trans ((congrFun h k).trans (hS k hk).2.symm)
      · exact (hOut k hk).1
  by_cases h : σ = τ
  · rw [h, hiff.mp h]; simp
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun h' => h (hiff.mpr h'))]

theorem supportedOn_conjTranspose {d n : ℕ} {S : Finset (Fin n)} {B : LocalObs d n}
    (hB : SupportedOn S B) : SupportedOn S Bᴴ := by
  refine ⟨fun σ τ ⟨k, hk, hne⟩ => by
    simp only [Matrix.conjTranspose_apply, hB.1 τ σ ⟨k, hk, hne.symm⟩, star_zero], ?_⟩
  intro σ τ σ' τ' hS hOut
  simp only [Matrix.conjTranspose_apply]
  exact congrArg star (hB.2 τ σ τ' σ' (fun k hk => ⟨(hS k hk).2, (hS k hk).1⟩)
    (fun k hk => ⟨(hOut k hk).1.symm, (hOut k hk).2.symm⟩))

theorem supportedOn_mul {d n : ℕ} {S : Finset (Fin n)} {A B : LocalObs d n}
    (hA : SupportedOn S A) (hB : SupportedOn S B) : SupportedOn S (A * B) := by
  constructor
  · intro σ τ ⟨k, hk, hne⟩
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun ρ _ => ?_)
    by_cases h1 : σ k = ρ k
    · have h2 : ρ k ≠ τ k := fun h => hne (h1.trans h)
      rw [hB.1 ρ τ ⟨k, hk, h2⟩, mul_zero]
    · rw [hA.1 σ ρ ⟨k, hk, h1⟩, zero_mul]
  · intro σ τ σ' τ' hS hOut
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let swap : (Fin n → Fin d) → (Fin n → Fin d) := fun ρ k => if k ∈ S then ρ k else σ' k
    let swapInv : (Fin n → Fin d) → (Fin n → Fin d) := fun ρ k => if k ∈ S then ρ k else σ k
    let F1 : Finset (Fin n → Fin d) := Finset.univ.filter (fun ρ => ∀ k, k ∉ S → σ k = ρ k)
    let F2 : Finset (Fin n → Fin d) := Finset.univ.filter (fun ρ => ∀ k, k ∉ S → σ' k = ρ k)
    have hsum1 : ∑ ρ, A σ ρ * B ρ τ = ∑ ρ ∈ F1, A σ ρ * B ρ τ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      by_cases hρ : ∀ k, k ∉ S → σ k = ρ k
      · rw [if_pos hρ]
      · rw [if_neg hρ]; push_neg at hρ; obtain ⟨k, hk, hne⟩ := hρ; rw [hA.1 σ ρ ⟨k, hk, hne⟩, zero_mul]
    have hsum2 : ∑ ρ, A σ' ρ * B ρ τ' = ∑ ρ ∈ F2, A σ' ρ * B ρ τ' := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      by_cases hρ : ∀ k, k ∉ S → σ' k = ρ k
      · rw [if_pos hρ]
      · rw [if_neg hρ]; push_neg at hρ; obtain ⟨k, hk, hne⟩ := hρ; rw [hA.1 σ' ρ ⟨k, hk, hne⟩, zero_mul]
    rw [hsum1, hsum2]
    refine Finset.sum_nbij' swap swapInv
      (fun ρ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => by simp [swap, hk]⟩)
      (fun ρ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => by simp [swapInv, hk]⟩)
      (fun ρ hρ => by
        funext k; by_cases hk : k ∈ S <;> simp [swap, swapInv, hk]
        exact (Finset.mem_filter.mp hρ).2 k hk)
      (fun ρ hρ => by
        funext k; by_cases hk : k ∈ S <;> simp [swap, swapInv, hk]
        exact (Finset.mem_filter.mp hρ).2 k hk)
      (fun ρ hρ => ?_)
    have hρ' := (Finset.mem_filter.mp hρ).2
    have hAeq : A σ ρ = A σ' (swap ρ) :=
      hA.2 σ ρ σ' (swap ρ)
        (fun k hk => ⟨(hS k hk).1, by simp [swap, hk]⟩)
        (fun k hk => ⟨hρ' k hk, by simp [swap, hk]⟩)
    have hBeq : B ρ τ = B (swap ρ) τ' :=
      hB.2 ρ τ (swap ρ) τ'
        (fun k hk => ⟨by simp [swap, hk], (hS k hk).2⟩)
        (fun k hk => ⟨(hρ' k hk).symm.trans (hOut k hk).1, by simp [swap, hk, (hOut k hk).2]⟩)
    rw [hAeq, hBeq]

/-- Two operators supported on disjoint site sets commute! -/
theorem supportedOn_comm_of_disjoint {d n : ℕ} {S T : Finset (Fin n)} (hdisj : Disjoint S T)
    {A B : LocalObs d n} (hA : SupportedOn S A) (hB : SupportedOn T B) :
    A * B = B * A := by
  have heval : ∀ {X Y : Finset (Fin n)} {M N : LocalObs d n}
      (_hD : Disjoint X Y) (_hM : SupportedOn X M) (_hN : SupportedOn Y N)
      (σ τ : Fin n → Fin d),
      (M * N) σ τ =
        if ∀ k : Fin n, k ∉ X → k ∉ Y → σ k = τ k then
          let ρ₀ : Fin n → Fin d := fun k => if k ∈ X then τ k else σ k
          M σ ρ₀ * N ρ₀ τ
        else 0 := by
    intro X Y M N hD hM hN σ τ
    rw [Matrix.mul_apply]
    split_ifs with hagree
    · let ρ₀ : Fin n → Fin d := fun k => if k ∈ X then τ k else σ k
      rw [Finset.sum_eq_single ρ₀]
      · intro ρ _ hne
        by_cases h1 : ∀ k, k ∉ X → σ k = ρ k
        · by_cases h2 : ∀ k, k ∉ Y → ρ k = τ k
          · exfalso; apply hne; funext k
            by_cases hkX : k ∈ X
            · have hkY : k ∉ Y := Finset.disjoint_left.mp hD hkX
              simp [ρ₀, hkX, h2 k hkY]
            · simp [ρ₀, hkX, (h1 k hkX).symm]
          · push_neg at h2; obtain ⟨k, hk, h2'⟩ := h2; rw [hN.1 ρ τ ⟨k, hk, h2'⟩, mul_zero]
        · push_neg at h1; obtain ⟨k, hk, h1'⟩ := h1; rw [hM.1 σ ρ ⟨k, hk, h1'⟩, zero_mul]
      · intro h; exact absurd (Finset.mem_univ ρ₀) h
    · refine Finset.sum_eq_zero (fun ρ _ => ?_)
      push_neg at hagree
      obtain ⟨k, hkX, hkY, hne⟩ := hagree
      by_cases h1 : σ k = ρ k
      · rw [hN.1 ρ τ ⟨k, hkY, fun h => hne (h1.trans h)⟩, mul_zero]
      · rw [hM.1 σ ρ ⟨k, hkX, h1⟩, zero_mul]
  ext σ τ
  rw [heval hdisj hA hB σ τ, heval hdisj.symm hB hA σ τ]
  split_ifs with h1 h2 h2
  · have hAeq : A σ (fun k => if k ∈ S then τ k else σ k) = A (fun k => if k ∈ T then τ k else σ k) τ := by
      refine hA.2 _ _ _ _ (fun k hkS => ?_) (fun k hkS => ?_)
      · have hkT : k ∉ T := Finset.disjoint_left.mp hdisj hkS
        simp [hkS, hkT]
      · by_cases hkT : k ∈ T
        · simp [hkS, hkT]
        · simp [hkS, hkT, h1 k hkS hkT]
    have hBeq : B (fun k => if k ∈ S then τ k else σ k) τ = B σ (fun k => if k ∈ T then τ k else σ k) := by
      refine hB.2 _ _ _ _ (fun k hkT => ?_) (fun k hkT => ?_)
      · have hkS : k ∉ S := Finset.disjoint_right.mp hdisj hkT
        simp [hkS, hkT]
      · by_cases hkS : k ∈ S
        · simp [hkS, hkT]
        · simp [hkS, hkT, h1 k hkS hkT]
    dsimp only
    rw [hAeq, hBeq, mul_comm]
  · exact absurd (fun k hkT hkS => h1 k hkS hkT) h2
  · exact absurd (fun k hkS hkT => h2 k hkT hkS) h1
  · rfl

-- `ringArc` is defined in `Defs/ExternalInputs.lean`.

theorem mem_ringArc_iff {n : ℕ} (hn : 0 < n) (p len : ℕ) (k : Fin n) :
    k ∈ ringArc hn p len ↔ ∃ j : Fin len, ringSite n hn ⟨p % n, Nat.mod_lt _ hn⟩ j.val = k := by
  simp [ringArc]

theorem embedOnRing_supportedOn {d len n : ℕ} (hn : 0 < n) (p : ℕ) (A : LocalObs d len) :
    SupportedOn (ringArc hn p len) (embedOnRing hn ⟨p % n, Nat.mod_lt _ hn⟩ A) := by
  constructor
  · intro σ τ ⟨k, hk, hne⟩
    unfold embedOnRing
    have hnot : ¬ (∀ k' : Fin n, (∀ j : Fin len, ringSite n hn ⟨p % n, Nat.mod_lt _ hn⟩ j.val ≠ k') → σ k' = τ k') := by
      intro hall
      exact hne (hall k (fun j hj => hk ((mem_ringArc_iff hn p len k).mpr ⟨j, hj⟩)))
    rw [if_neg hnot]
  · intro σ τ σ' τ' hS hOut
    unfold embedOnRing
    have h1 : ∀ k : Fin n, (∀ j : Fin len, ringSite n hn ⟨p % n, Nat.mod_lt _ hn⟩ j.val ≠ k) → σ k = τ k :=
      fun k hk => (hOut k (fun hm => let ⟨j, hj⟩ := (mem_ringArc_iff hn p len k).mp hm; hk j hj)).1
    have h2 : ∀ k : Fin n, (∀ j : Fin len, ringSite n hn ⟨p % n, Nat.mod_lt _ hn⟩ j.val ≠ k) → σ' k = τ' k :=
      fun k hk => (hOut k (fun hm => let ⟨j, hj⟩ := (mem_ringArc_iff hn p len k).mp hm; hk j hj)).2
    rw [if_pos h1, if_pos h2]
    congr 1
    · funext j; exact (hS _ ((mem_ringArc_iff hn p len _).mpr ⟨j, rfl⟩)).1
    · funext j; exact (hS _ ((mem_ringArc_iff hn p len _).mpr ⟨j, rfl⟩)).2

/-! ### Part 2: General `RingGateLayer` Light-Cone Propagation & Gate-Locality -/

-- `RingGate`, `RingGate.arc`, `RingGate.mat` are defined in `Defs/ExternalInputs.lean`.

theorem RingGate.mat_unitary {dDbl n : ℕ} (hn : 0 < n) (g : RingGate dDbl n) :
    g.mat hn * (g.mat hn)ᴴ = 1 ∧ (g.mat hn)ᴴ * g.mat hn = 1 := by
  unfold RingGate.mat
  rw [embedOnRing_conjTranspose_sf, embedOnRing_mul_sf hn g.hLenLe,
    embedOnRing_mul_sf hn g.hLenLe, g.hU_mul_conj, g.hU_conj_mul, embedOnRing_one_sf]
  exact ⟨rfl, rfl⟩

theorem RingGate.mat_supportedOn {dDbl n : ℕ} (hn : 0 < n) (g : RingGate dDbl n) :
    SupportedOn (g.arc hn) (g.mat hn) :=
  embedOnRing_supportedOn hn g.start g.U

-- `RingGateLayer`, `RingGateLayer.unitary`, `ringCircuitUnitary`, `RingGateLayer.AgreesOnRegion`
-- are defined in `Defs/ExternalInputs.lean`.

private theorem list_prod_unitary_sf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ms : List (Matrix ι ι ℂ)) (hu : ∀ M ∈ ms, M * Mᴴ = 1 ∧ Mᴴ * M = 1) :
    ms.prod * ms.prodᴴ = 1 ∧ ms.prodᴴ * ms.prod = 1 := by
  induction ms with
  | nil => simp
  | cons M tl ih =>
    have hM := hu M (List.mem_cons_self ..)
    have htl := ih (fun N hN => hu N (List.mem_cons_of_mem M hN))
    simp only [List.prod_cons, Matrix.conjTranspose_mul]
    constructor
    · calc M * tl.prod * (tl.prodᴴ * Mᴴ)
          = M * (tl.prod * tl.prodᴴ) * Mᴴ := by simp [Matrix.mul_assoc]
        _ = M * 1 * Mᴴ := by rw [htl.1]
        _ = 1 := by rw [Matrix.mul_one, hM.1]
    · calc tl.prodᴴ * Mᴴ * (M * tl.prod)
          = tl.prodᴴ * (Mᴴ * M) * tl.prod := by simp [Matrix.mul_assoc]
        _ = tl.prodᴴ * 1 * tl.prod := by rw [hM.2]
        _ = 1 := by rw [Matrix.mul_one, htl.2]

private theorem list_prod_comm_left_sf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Matrix ι ι ℂ) (ms : List (Matrix ι ι ℂ)) (hc : ∀ M ∈ ms, a * M = M * a) :
    a * ms.prod = ms.prod * a := by
  induction ms with
  | nil => simp
  | cons M tl ih =>
    rw [List.prod_cons, ← Matrix.mul_assoc, hc M (List.mem_cons_self ..),
      Matrix.mul_assoc, ih (fun N hN => hc N (List.mem_cons_of_mem M hN)), ← Matrix.mul_assoc]

private theorem list_prod_partition_comm_sf {α : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : α → Matrix ι ι ℂ) (p : α → Bool) (xs : List α)
    (hc : xs.Pairwise (fun a b => f a * f b = f b * f a)) :
    (xs.map f).prod = ((xs.filter p).map f).prod * ((xs.filter (fun x => !p x)).map f).prod := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    rw [List.pairwise_cons] at hc
    have htl := ih hc.2
    rw [List.map_cons, List.prod_cons, List.filter_cons, List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, List.prod_cons]
      rw [htl, ← Matrix.mul_assoc]
      have hcomm : f x * ((tl.filter p).map f).prod = ((tl.filter p).map f).prod * f x := by
        apply list_prod_comm_left_sf
        intro M hM
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hM
        exact hc.1 y (List.mem_filter.mp hy).1
      rw [hcomm, Matrix.mul_assoc]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.map_cons, List.prod_cons]
      rw [htl, Matrix.mul_assoc]

private theorem list_prod_perm_comm_sf {α : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : α → Matrix ι ι ℂ) {xs ys : List α} (hperm : xs.Perm ys)
    (hc : ∀ x ∈ xs, ∀ y ∈ xs, f x * f y = f y * f x) :
    (xs.map f).prod = (ys.map f).prod := by
  induction hperm with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih (fun a ha b hb => hc a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))]
  | swap x y l =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
    rw [hc y (List.mem_cons_self ..) x (List.mem_cons_of_mem y (List.mem_cons_self ..))]
  | trans hp1 _ ih1 ih2 =>
    rw [ih1 hc, ih2 (fun a ha b hb => hc a (hp1.mem_iff.mpr ha) b (hp1.mem_iff.mpr hb))]

/-- The expanded support after one `RingGateLayer` acts on `A`: `A` union the arcs of all gates
intersecting `A`. -/
def RingGateLayer.propagateSupport {dDbl n : ℕ} {hn : 0 < n}
    (L : RingGateLayer dDbl n hn) (A : Finset (Fin n)) : Finset (Fin n) :=
  A ∪ (L.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) A))).foldr (fun g s => g.arc hn ∪ s) ∅

private theorem mem_foldr_union {α β : Type*} [DecidableEq β] (f : α → Finset β)
    (gs : List α) (x : β) :
    x ∈ gs.foldr (fun g s => f g ∪ s) ∅ ↔ ∃ g ∈ gs, x ∈ f g := by
  induction gs with
  | nil => simp
  | cons g tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

theorem RingGateLayer.subset_propagateSupport {dDbl n : ℕ} {hn : 0 < n}
    (L : RingGateLayer dDbl n hn) (A : Finset (Fin n)) :
    A ⊆ L.propagateSupport A := Finset.subset_union_left

theorem RingGateLayer.gate_arc_subset_propagateSupport {dDbl n : ℕ} {hn : 0 < n}
    (L : RingGateLayer dDbl n hn) (A : Finset (Fin n)) {g : RingGate dDbl n}
    (hg : g ∈ L.gates) (hhit : ¬ Disjoint (g.arc hn) A) :
    g.arc hn ⊆ L.propagateSupport A := by
  intro x hx
  apply Finset.mem_union_right
  rw [mem_foldr_union]
  exact ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true hhit⟩, hx⟩

/-- **Single-layer Light-Cone & Gate-Locality Theorem (pure finite-dimensional matrix algebra):**
For ANY `RingGateLayer` `L` and ANY operator `B` supported on `A : Finset (Fin n)`:
1. `L.unitary * B * L.unitaryᴴ` depends ONLY on the gates of `L` intersecting `A`:
   `L.unitary * B * L.unitaryᴴ = U_hit * B * U_hitᴴ`;
2. `L.unitary * B * L.unitaryᴴ` is supported on `L.propagateSupport A`. -/
theorem ringGateLayer_conj_lightCone {dDbl n : ℕ} {hn : 0 < n}
    (L : RingGateLayer dDbl n hn) (A : Finset (Fin n)) (B : LocalObs dDbl n)
    (hB : SupportedOn A B) :
    let hitGates := L.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) A))
    let U_hit : LocalObs dDbl n := (hitGates.map (fun g => g.mat hn)).prod
    L.unitary * B * L.unitaryᴴ = U_hit * B * U_hitᴴ ∧
    SupportedOn (L.propagateSupport A) (L.unitary * B * L.unitaryᴴ) := by
  intro hitGates U_hit
  let p : RingGate dDbl n → Bool := fun g => decide (¬ Disjoint (g.arc hn) A)
  let missGates := L.gates.filter (fun g => !p g)
  let U_miss : LocalObs dDbl n := (missGates.map (fun g => g.mat hn)).prod
  have hcomm_gates : L.gates.Pairwise (fun g₁ g₂ => g₁.mat hn * g₂.mat hn = g₂.mat hn * g₁.mat hn) :=
    List.Pairwise.imp (fun h => supportedOn_comm_of_disjoint h (RingGate.mat_supportedOn hn _)
      (RingGate.mat_supportedOn hn _)) L.hDisjoint
  have hpart : L.unitary = U_hit * U_miss := by
    unfold RingGateLayer.unitary
    exact list_prod_partition_comm_sf (ι := Fin n → Fin dDbl) (fun g => g.mat hn) p L.gates hcomm_gates
  have hUmiss_unit : U_miss * U_missᴴ = 1 ∧ U_missᴴ * U_miss = 1 :=
    list_prod_unitary_sf _ (fun M hM => by
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hM
      exact g.mat_unitary hn)
  have hUmiss_comm_B : U_miss * B = B * U_miss := by
    have hrev : B * U_miss = U_miss * B := by
      apply list_prod_comm_left_sf
      intro M hM
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hM
      have hdisj : Disjoint A (g.arc hn) := by
        have hfp := (List.mem_filter.mp hg).2
        simp only [p, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hfp
        exact hfp.symm
      exact supportedOn_comm_of_disjoint hdisj hB (g.mat_supportedOn hn)
    exact hrev.symm
  have hconj : L.unitary * B * L.unitaryᴴ = U_hit * B * U_hitᴴ := by
    rw [hpart, Matrix.conjTranspose_mul]
    calc U_hit * U_miss * B * (U_missᴴ * U_hitᴴ)
        = U_hit * (U_miss * B) * U_missᴴ * U_hitᴴ := by simp [Matrix.mul_assoc]
      _ = U_hit * (B * U_miss) * U_missᴴ * U_hitᴴ := by rw [hUmiss_comm_B]
      _ = U_hit * B * (U_miss * U_missᴴ) * U_hitᴴ := by simp [Matrix.mul_assoc]
      _ = U_hit * B * 1 * U_hitᴴ := by rw [hUmiss_unit.1]
      _ = U_hit * B * U_hitᴴ := by rw [Matrix.mul_one]
  refine ⟨hconj, ?_⟩
  rw [hconj]
  have hUhit_supp : SupportedOn (L.propagateSupport A) U_hit := by
    suffices ∀ gs : List (RingGate dDbl n), (∀ g ∈ gs, g.arc hn ⊆ L.propagateSupport A) →
        SupportedOn (L.propagateSupport A) (gs.map (fun g => g.mat hn)).prod from
      this hitGates (fun g hg => by
        have hmem := List.mem_filter.mp hg
        exact L.gate_arc_subset_propagateSupport A hmem.1 (of_decide_eq_true hmem.2))
    intro gs
    induction gs with
    | nil => intro _; exact supportedOn_one _
    | cons g tl ih =>
      intro hall
      simp only [List.map_cons, List.prod_cons]
      exact supportedOn_mul
        (supportedOn_mono (hall g (List.mem_cons_self ..)) (g.mat_supportedOn hn))
        (ih (fun g' hg' => hall g' (List.mem_cons_of_mem g hg')))
  exact supportedOn_mul (supportedOn_mul hUhit_supp (supportedOn_mono (L.subset_propagateSupport A) hB))
    (supportedOn_conjTranspose hUhit_supp)

/-- If two `RingGateLayer`s agree on a region `R` containing `A`, then conjugating any
`A`-supported operator gives the EXACT SAME result (and the EXACT SAME propagated support!). -/
theorem ringGateLayer_conj_eq_of_agreesOnRegion {dDbl n : ℕ} {hn : 0 < n}
    (L₁ L₂ : RingGateLayer dDbl n hn) (R A : Finset (Fin n)) (hAR : A ⊆ R)
    (hagree : L₁.AgreesOnRegion L₂ R) (B : LocalObs dDbl n) (hB : SupportedOn A B) :
    L₁.unitary * B * L₁.unitaryᴴ = L₂.unitary * B * L₂.unitaryᴴ ∧
    L₁.propagateSupport A = L₂.propagateSupport A := by
  have hfilt_eq : ∀ L : RingGateLayer dDbl n hn,
      L.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) A)) =
      (L.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) R))).filter
        (fun g => decide (¬ Disjoint (g.arc hn) A)) := by
    intro L
    rw [List.filter_filter]
    refine List.filter_congr (fun g _ => ?_)
    by_cases hA : ¬ Disjoint (g.arc hn) A
    · have hR : ¬ Disjoint (g.arc hn) R := fun hd => hA (Disjoint.mono_right hAR hd)
      simp [hA, hR]
    · simp [hA]
  have hpermA :
      (L₁.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) A))).Perm
      (L₂.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) A))) := by
    rw [hfilt_eq L₁, hfilt_eq L₂]
    exact hagree.filter _
  have hUeq :
      ((L₁.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) A))).map (fun g => g.mat hn)).prod =
      ((L₂.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) A))).map (fun g => g.mat hn)).prod := by
    apply list_prod_perm_comm_sf (fun g => g.mat hn) hpermA
    have hp : (L₁.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) A))).Pairwise
        (fun g₁ g₂ => Disjoint (g₁.arc hn) (g₂.arc hn)) := L₁.hDisjoint.filter _
    have hp_symm : ∀ g₁ ∈ L₁.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) A)),
        ∀ g₂ ∈ L₁.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) A)),
        g₁.mat hn * g₂.mat hn = g₂.mat hn * g₁.mat hn := by
      have hp_gen : ∀ gs : List (RingGate dDbl n),
          gs.Pairwise (fun g₁ g₂ => Disjoint (g₁.arc hn) (g₂.arc hn)) →
          ∀ g₁ ∈ gs, ∀ g₂ ∈ gs, g₁.mat hn * g₂.mat hn = g₂.mat hn * g₁.mat hn := by
        intro gs hpg
        induction gs with
        | nil => intro _ h; exact absurd h List.not_mem_nil
        | cons x tl ih =>
          rw [List.pairwise_cons] at hpg
          intro a ha b hb
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact supportedOn_comm_of_disjoint (hpg.1 b hb') (a.mat_supportedOn hn) (b.mat_supportedOn hn)
          · exact (supportedOn_comm_of_disjoint (hpg.1 a ha') (b.mat_supportedOn hn) (a.mat_supportedOn hn)).symm
          · exact ih hpg.2 a ha' b hb'
      exact hp_gen _ hp
    exact hp_symm
  have h1 := ringGateLayer_conj_lightCone L₁ A B hB
  have h2 := ringGateLayer_conj_lightCone L₂ A B hB
  refine ⟨by rw [h1.1, h2.1, hUeq], ?_⟩
  unfold RingGateLayer.propagateSupport
  ext x
  simp only [Finset.mem_union, mem_foldr_union]
  constructor
  · rintro (hx | ⟨g, hg, hxg⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨g, hpermA.mem_iff.mp hg, hxg⟩
  · rintro (hx | ⟨g, hg, hxg⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨g, hpermA.mem_iff.mpr hg, hxg⟩

/-! ### Part 3: Periodic `UnroundedPeriodicCircuit` as `RingGateLayer`s -/

private theorem nat_mod_add_cancel_sf {n a b c : ℕ} (hn : 0 < n)
    (h : (c + a) % n = (c + b) % n) : a % n = b % n := by
  have h1 : (c % n + a % n) % n = (c % n + b % n) % n := by
    simpa [Nat.add_mod] using h
  have hc : c % n < n := Nat.mod_lt c hn
  have ha : a % n < n := Nat.mod_lt a hn
  have hb : b % n < n := Nat.mod_lt b hn
  set x := c % n
  set y := a % n
  set z := b % n
  by_cases c1 : x + y < n <;> by_cases c2 : x + z < n
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt c2] at h1; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

private theorem unroundedGate_disj_same {dDbl period n : ℕ} (hn : 0 < n)
    (hP : 1 ≤ period) (hpn : period ∣ n)
    (g : UnroundedPeriodicGate dDbl period) {q₁ q₂ : ℕ}
    (hq₁ : q₁ < n / period) (hq₂ : q₂ < n / period) (hqne : q₁ ≠ q₂) :
    Disjoint (ringArc hn (q₁ * period + g.start) g.len)
      (ringArc hn (q₂ * period + g.start) g.len) := by
  have hkn_eq : n / period * period = n := Nat.div_mul_cancel hpn
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i, hi⟩ := (mem_ringArc_iff hn _ _ x).mp hx₁
  obtain ⟨j, hj⟩ := (mem_ringArc_iff hn _ _ x).mp hx₂
  have heq : (q₁ * period + g.start + i.val) % n = (q₂ * period + g.start + j.val) % n := by
    have hv := congrArg Fin.val (hi.trans hj.symm)
    simpa only [ringSite, Nat.mod_add_mod] using hv
  have hmodP : (g.start + i.val) % period = (g.start + j.val) % period := by
    have h1 := congrArg (· % period) heq
    rw [Nat.mod_mod_of_dvd _ hpn, Nat.mod_mod_of_dvd _ hpn,
      Nat.add_assoc, Nat.add_assoc, Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at h1
    exact h1
  have hij : i.val = j.val := by
    have hiP : i.val < period := lt_of_lt_of_le i.isLt g.hLenLe
    have hjP : j.val < period := lt_of_lt_of_le j.isLt g.hLenLe
    have hs : g.start < period := g.hStart
    by_cases c1 : g.start + i.val < period <;> by_cases c2 : g.start + j.val < period
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmodP; omega
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hmodP; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt c2] at hmodP; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmodP; omega
  rw [hij] at heq
  have hlt1 : q₁ * period < n := by
    calc q₁ * period < n / period * period := Nat.mul_lt_mul_of_pos_right hq₁ (by omega)
      _ = n := hkn_eq
  have hlt2 : q₂ * period < n := by
    calc q₂ * period < n / period * period := Nat.mul_lt_mul_of_pos_right hq₂ (by omega)
      _ = n := hkn_eq
  have hadd_cancel : q₁ * period = q₂ * period := by
    have hmod_eq : ((g.start + j.val) + q₁ * period) % n = ((g.start + j.val) + q₂ * period) % n := by
      have ha : g.start + j.val + q₁ * period = q₁ * period + g.start + j.val := by omega
      have hb : g.start + j.val + q₂ * period = q₂ * period + g.start + j.val := by omega
      rw [ha, hb]; exact heq
    have hcan := nat_mod_add_cancel_sf hn hmod_eq
    rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hcan
  exact hqne (Nat.eq_of_mul_eq_mul_right (by omega) hadd_cancel)

private theorem unroundedGate_disj_diff {dDbl period n : ℕ} (hn : 0 < n) (hpn : period ∣ n)
    {g₁ g₂ : UnroundedPeriodicGate dDbl period}
    (hd : ∀ (i : Fin g₁.len) (j : Fin g₂.len), (g₁.start + i.val) % period ≠ (g₂.start + j.val) % period)
    (q₁ q₂ : ℕ) :
    Disjoint (ringArc hn (q₁ * period + g₁.start) g₁.len)
      (ringArc hn (q₂ * period + g₂.start) g₂.len) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i, hi⟩ := (mem_ringArc_iff hn _ _ x).mp hx₁
  obtain ⟨j, hj⟩ := (mem_ringArc_iff hn _ _ x).mp hx₂
  have heq : (q₁ * period + g₁.start + i.val) % n = (q₂ * period + g₂.start + j.val) % n := by
    have hv := congrArg Fin.val (hi.trans hj.symm)
    simpa only [ringSite, Nat.mod_add_mod] using hv
  have h1 := congrArg (· % period) heq
  rw [Nat.mod_mod_of_dvd _ hpn, Nat.mod_mod_of_dvd _ hpn,
    Nat.add_assoc, Nat.add_assoc, Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at h1
  exact hd i j h1

private theorem unroundedLayer_gates_disjoint_on_ring {dDbl period n : ℕ} (hn : 0 < n)
    (hP : 1 ≤ period) (hpn : period ∣ n)
    (layer : UnroundedPeriodicGateLayer dDbl period) :
    let kn := n / period
    (layer.gates.flatMap (fun g => (List.range kn).map (fun q => (g, q)))).Pairwise
      (fun a b => Disjoint (ringArc hn (a.2 * period + a.1.start) a.1.len)
        (ringArc hn (b.2 * period + b.1.start) b.1.len)) := by
  intro kn
  rw [List.pairwise_flatMap]
  refine ⟨fun g _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {q₁ q₂} hq₁ hq₂ hlt =>
      unroundedGate_disj_same hn hP hpn g (List.mem_range.mp hq₁) (List.mem_range.mp hq₂) (ne_of_lt hlt))
      List.pairwise_lt_range
  · refine List.Pairwise.imp (fun {g₁ g₂} hd => ?_) layer.hDisjoint
    intro a ha b hb
    obtain ⟨q₁, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q₂, _, rfl⟩ := List.mem_map.mp hb
    exact unroundedGate_disj_diff hn hpn hd q₁ q₂

/-- Convert an `UnroundedPeriodicGateLayer` to a concrete `RingGateLayer` on an `n`-site ring
(whenever `period ∣ n`). -/
def UnroundedPeriodicGateLayer.toRingGateLayer {dDbl period n : ℕ} (hn : 0 < n)
    (hP : 1 ≤ period) (hpn : period ∣ n)
    (layer : UnroundedPeriodicGateLayer dDbl period) : RingGateLayer dDbl n hn :=
  let hP_le_n : period ≤ n := Nat.le_of_dvd hn hpn
  let mk (g : UnroundedPeriodicGate dDbl period) (q : ℕ) : RingGate dDbl n :=
    { start := q * period + g.start
      len := g.len
      hLen := g.hLen
      hLenLe := le_trans g.hLenLe hP_le_n
      U := g.U
      hU_mul_conj := g.hU_mul_conj
      hU_conj_mul := g.hU_conj_mul }
  { gates := layer.gates.flatMap (fun g => (List.range (n / period)).map (fun q => mk g q))
    hDisjoint := by
      have hraw := unroundedLayer_gates_disjoint_on_ring hn hP hpn layer
      have hmap :
          layer.gates.flatMap (fun g => (List.range (n / period)).map (fun q => mk g q)) =
          (layer.gates.flatMap (fun g => (List.range (n / period)).map (fun q => (g, q)))).map
            (fun gq => mk gq.1 gq.2) := by
        rw [List.map_flatMap]
        congr 1; funext g; rw [List.map_map]; rfl
      rw [hmap, List.pairwise_map]
      exact hraw }

private theorem foldl_mul_eq_mul_prod_sf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ms : List (Matrix ι ι ℂ)) (acc : Matrix ι ι ℂ) :
    ms.foldl (· * ·) acc = acc * ms.prod := by
  induction ms generalizing acc with
  | nil => simp
  | cons M tl ih => rw [List.foldl_cons, List.prod_cons, ih, Matrix.mul_assoc]

theorem UnroundedPeriodicGateLayer.toRingGateLayer_unitary_eq {dDbl period n : ℕ}
    (hn : 0 < n) (hP : 1 ≤ period) (hpn : period ∣ n)
    (layer : UnroundedPeriodicGateLayer dDbl period) :
    (layer.toRingGateLayer hn hP hpn).unitary = unroundedLayerUnitaryOnRing hn hP layer := by
  unfold RingGateLayer.unitary UnroundedPeriodicGateLayer.toRingGateLayer unroundedLayerUnitaryOnRing
  dsimp only
  rw [List.map_flatMap]
  suffices ∀ (gs : List (UnroundedPeriodicGate dDbl period)) (acc : LocalObs dDbl n),
      gs.foldl (fun a g => (List.range (n / period)).foldl (fun a' q =>
        a' * embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ g.U) a) acc =
      acc * (gs.flatMap (fun g => ((List.range (n / period)).map (fun q =>
        ({ start := q * period + g.start, len := g.len, hLen := g.hLen,
           hLenLe := le_trans g.hLenLe (Nat.le_of_dvd hn hpn), U := g.U,
           hU_mul_conj := g.hU_mul_conj, hU_conj_mul := g.hU_conj_mul } : RingGate dDbl n))).map
          (fun rg => rg.mat hn))).prod by
    simpa [Matrix.one_mul] using (this layer.gates 1).symm
  intro gs
  induction gs with
  | nil => intro acc; simp
  | cons g tl ih =>
    intro acc
    rw [List.foldl_cons, List.flatMap_cons, List.prod_append, ih, ← Matrix.mul_assoc]
    congr 1
    have hinner : (List.range (n / period)).foldl (fun a' q =>
        a' * embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ g.U) acc =
      ((List.range (n / period)).map (fun q =>
        embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ g.U)).foldl (· * ·) acc := by
      rw [List.foldl_map]
    rw [hinner, foldl_mul_eq_mul_prod_sf, List.map_map]
    rfl

theorem UnroundedPeriodicGateLayer.gate_len_le_maxGateLen {dDbl period : ℕ}
    (layer : UnroundedPeriodicGateLayer dDbl period)
    {g : UnroundedPeriodicGate dDbl period} (hg : g ∈ layer.gates) :
    g.len ≤ layer.maxGateLen := by
  unfold UnroundedPeriodicGateLayer.maxGateLen
  have hmem : g.len ∈ layer.gates.map (·.len) := List.mem_map.mpr ⟨g, hg, rfl⟩
  suffices ∀ (xs : List ℕ) (a : ℕ), a ≤ xs.foldl max a ∧ ∀ x ∈ xs, x ≤ xs.foldl max a from
    (this _ 0).2 g.len hmem
  intro xs
  induction xs with
  | nil => intro a; exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | cons y tl ih =>
    intro a
    rw [List.foldl_cons]
    have htl := ih (max a y)
    refine ⟨le_trans (le_max_left a y) htl.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxtl
    · exact le_trans (le_max_right a x) htl.1
    · exact htl.2 x hxtl

theorem UnroundedPeriodicGateLayer.toRingGateLayer_gate_len_le {dDbl period n : ℕ}
    (hn : 0 < n) (hP : 1 ≤ period) (hpn : period ∣ n)
    (layer : UnroundedPeriodicGateLayer dDbl period)
    {g : RingGate dDbl n} (hg : g ∈ (layer.toRingGateLayer hn hP hpn).gates) :
    g.len ≤ layer.maxGateLen := by
  unfold UnroundedPeriodicGateLayer.toRingGateLayer at hg
  dsimp only at hg
  rw [List.mem_flatMap] at hg
  obtain ⟨g₀, hg₀, hq⟩ := hg
  rw [List.mem_map] at hq
  obtain ⟨_, _, rfl⟩ := hq
  exact layer.gate_len_le_maxGateLen hg₀

/-- Convert an `UnroundedPeriodicCircuit` to a list of `RingGateLayer`s on an `n`-site ring. -/
def UnroundedPeriodicCircuit.toRingGateLayers {spec : SpinChainSpec}
    (circ : UnroundedPeriodicCircuit spec) (n : ℕ) (hn : 0 < n) (hpn : circ.period ∣ n) :
    List (RingGateLayer (spec.d * spec.d) n hn) :=
  circ.layers.map (fun layer => layer.toRingGateLayer hn circ.hPeriod hpn)

theorem UnroundedPeriodicCircuit.toRingGateLayers_unitary_eq {spec : SpinChainSpec}
    (circ : UnroundedPeriodicCircuit spec) (n : ℕ) (hn : 0 < n) (hpn : circ.period ∣ n) :
    ringCircuitUnitary (circ.toRingGateLayers n hn hpn) =
      unroundedCircuitUnitaryOnRing circ n hn := by
  unfold ringCircuitUnitary UnroundedPeriodicCircuit.toRingGateLayers unroundedCircuitUnitaryOnRing
  rw [List.foldl_map]
  suffices ∀ (ls : List (UnroundedPeriodicGateLayer (spec.d * spec.d) circ.period))
      (acc : LocalObs (spec.d * spec.d) n),
      ls.foldl (fun a layer => (layer.toRingGateLayer hn circ.hPeriod hpn).unitary * a) acc =
      ls.foldl (fun a layer => unroundedLayerUnitaryOnRing hn circ.hPeriod layer * a) acc from
    this circ.layers 1
  intro ls
  induction ls with
  | nil => intro _; rfl
  | cons layer tl ih =>
    intro acc
    rw [List.foldl_cons, List.foldl_cons, layer.toRingGateLayer_unitary_eq hn circ.hPeriod hpn]
    exact ih _

/-! ### Part 4: Aligned Window Padding & Off-Window Vanishing After Centering -/

/-- Aligned `m`-block window `W = [w0 * b, (w0 + m) * b)` on an `L = b * Lblocks`-site ring. -/
def alignedWindowSites (b Lblocks m w0 : ℕ) : Finset (Fin (b * Lblocks)) :=
  Finset.univ.filter (fun k => w0 * b ≤ k.val ∧ k.val < (w0 + m) * b)

/-- Vacuum-padding embedding `J : (Fin m → Fin (dDbl ^ b)) → (Fin (b * Lblocks) → Fin dDbl)`
placing the `m` blocks in `[w0 * b, (w0 + m) * b)` via `blockedConfigEquiv` and `|0⟩` outside. -/
def alignedWindowPad {dDbl b Lblocks m : ℕ} (hdDbl : 0 < dDbl)
    (w0 : ℕ) (_hw : w0 + m ≤ Lblocks)
    (σ : Fin m → Fin (dDbl ^ b)) : Fin (b * Lblocks) → Fin dDbl :=
  fun k =>
    if h : w0 * b ≤ k.val ∧ k.val < (w0 + m) * b then
      blockedConfigEquiv dDbl b m σ ⟨k.val - w0 * b, by
        have hmul : (w0 + m) * b = w0 * b + m * b := Nat.add_mul w0 m b
        omega⟩
    else ⟨0, hdDbl⟩

/-- Block-level vacuum-padding embedding `(Fin m → Fin D) → (Fin Lblocks → Fin D)`. -/
def blockWindowPad {D Lblocks m : ℕ} (hD : 0 < D) (w0 : ℕ) (_hw : w0 + m ≤ Lblocks)
    (σ : Fin m → Fin D) : Fin Lblocks → Fin D :=
  fun j => if h : w0 ≤ j.val ∧ j.val < w0 + m then σ ⟨j.val - w0, by omega⟩ else ⟨0, hD⟩

theorem alignedWindowPad_injective {dDbl b Lblocks m : ℕ} (hdDbl : 0 < dDbl)
    (w0 : ℕ) (hw : w0 + m ≤ Lblocks) :
    Function.Injective (alignedWindowPad (dDbl := dDbl) (b := b) (Lblocks := Lblocks) (m := m) hdDbl w0 hw) := by
  intro σ τ h
  apply (blockedConfigEquiv dDbl b m).injective
  funext j
  have hkj : w0 * b + j.val < b * Lblocks := by
    have hj := j.isLt
    have h1 : (w0 + m) * b ≤ Lblocks * b := Nat.mul_le_mul_right b hw
    rw [Nat.mul_comm b Lblocks]; nlinarith
  have hk := congrFun h ⟨w0 * b + j.val, hkj⟩
  have hcond : w0 * b ≤ w0 * b + j.val ∧ w0 * b + j.val < (w0 + m) * b := by
    have hj := j.isLt; constructor <;> nlinarith
  simp only [alignedWindowPad, hcond, ↓reduceDIte] at hk
  have hfin : (⟨w0 * b + j.val - w0 * b, by have := j.isLt; omega⟩ : Fin (m * b)) = j :=
    Fin.ext (by dsimp; omega)
  simpa [hfin] using hk

private theorem finFunctionFinEquiv_symm_zero_sf {d b : ℕ} (hd : 0 < d) :
    (finFunctionFinEquiv (m := d) (n := b)).symm ⟨0, Nat.pow_pos hd⟩ = fun _ => ⟨0, hd⟩ := by
  apply finFunctionFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [finFunctionFinEquiv_apply]; simp

private theorem blockedConfigEquiv_zero_sf {d b m : ℕ} (hd : 0 < d) :
    blockedConfigEquiv d b m (fun _ => ⟨0, Nat.pow_pos hd⟩) = fun _ => ⟨0, hd⟩ := by
  funext k
  change (finFunctionFinEquiv (m := d) (n := b)).symm ⟨0, Nat.pow_pos hd⟩ _ = ⟨0, hd⟩
  rw [finFunctionFinEquiv_symm_zero_sf hd]

theorem alignedWindowPad_vac {dDbl b Lblocks m : ℕ} (hdDbl : 0 < dDbl)
    (w0 : ℕ) (hw : w0 + m ≤ Lblocks) :
    alignedWindowPad (dDbl := dDbl) (b := b) (Lblocks := Lblocks) (m := m) hdDbl w0 hw
      (fun _ => ⟨0, Nat.pow_pos hdDbl⟩) = fun _ => ⟨0, hdDbl⟩ := by
  funext k
  unfold alignedWindowPad
  split_ifs with h
  · rw [blockedConfigEquiv_zero_sf hdDbl]
  · rfl

/-- **Off-Window Vanishing After Centering (Item 2, pure finite-dimensional algebra):**
If an operator `B` on the `L = b * Lblocks`-site ring is supported on a site set `A`
**disjoint** from the aligned `m`-block window `W = [w0 * b, (w0 + m) * b)`, then after
centering by its vacuum expectation `B - B vac vac • 1`, its `alignedWindowPad`-compression
is identically `0`! -/
theorem centered_submatrix_eq_zero_of_disjoint {dDbl b Lblocks m : ℕ} (hdDbl : 0 < dDbl)
    (w0 : ℕ) (hw : w0 + m ≤ Lblocks)
    (A : Finset (Fin (b * Lblocks))) (hdisj : Disjoint A (alignedWindowSites b Lblocks m w0))
    (B : LocalObs dDbl (b * Lblocks)) (hB : SupportedOn A B) :
    let J := alignedWindowPad (dDbl := dDbl) (b := b) (Lblocks := Lblocks) (m := m) hdDbl w0 hw
    let vac : Fin (b * Lblocks) → Fin dDbl := fun _ => ⟨0, hdDbl⟩
    (B - B vac vac • (1 : LocalObs dDbl (b * Lblocks))).submatrix J J = 0 := by
  intro J vac
  ext σ τ
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply]
  by_cases hst : σ = τ
  · subst hst
    rw [Matrix.one_apply_eq, mul_one]
    have hBeq : B (J σ) (J σ) = B vac vac := by
      refine hB.2 (J σ) (J σ) vac vac (fun k hkA => ?_) (fun _ _ => ⟨rfl, rfl⟩)
      have hkNotW : k ∉ alignedWindowSites b Lblocks m w0 := Finset.disjoint_left.mp hdisj hkA
      simp only [alignedWindowSites, Finset.mem_filter, Finset.mem_univ, true_and] at hkNotW
      simp [J, alignedWindowPad, hkNotW, vac]
    rw [hBeq, sub_self]
  · have hJne : J σ ≠ J τ := fun h => hst (alignedWindowPad_injective hdDbl w0 hw h)
    rw [Matrix.one_apply_ne hJne, mul_zero, sub_zero]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hJne
    have hkW : k ∈ alignedWindowSites b Lblocks m w0 := by
      by_contra hkNotW
      simp only [alignedWindowSites, Finset.mem_filter, Finset.mem_univ, true_and] at hkNotW
      exact hk (by simp [J, alignedWindowPad, hkNotW])
    have hkNotA : k ∉ A := Finset.disjoint_right.mp hdisj hkW
    exact hB.1 (J σ) (J τ) ⟨k, hkNotA, hk⟩

/-! ### Part 5: Periodic Local Edge Matrix & Ring-Size Independence -/

/-- Exact ring-size-independent `2b`-site local layer unitary for `UnroundedPeriodicGateLayer`. -/
def unroundedLocalLayerUnitary {dDbl period : ℕ} (b : ℕ)
    (layer : UnroundedPeriodicGateLayer dDbl period) : LocalObs dDbl (2 * b) :=
  let gqs := (layer.gates.flatMap (fun g =>
    (List.range (2 * b / period)).map (fun q => (g, q)))).filter
      (fun gq => decide (gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b))
  (gqs.map (fun gq =>
    if h : gq.2 * period + gq.1.start + gq.1.len ≤ 2 * b then
      embedSubinterval (gq.2 * period + gq.1.start) h gq.1.U
    else 1)).prod

/-- Multi-layer local conjugation on `[0, 2 * b)` for `UnroundedPeriodicCircuit`. -/
def unroundedLocalCircConj {spec : SpinChainSpec} (circ : UnroundedPeriodicCircuit spec)
    (ls : List (UnroundedPeriodicGateLayer (spec.d * spec.d) circ.period))
    (op0 : LocalObs (spec.d * spec.d) (2 * circ.b)) :
    LocalObs (spec.d * spec.d) (2 * circ.b) :=
  ls.foldl (fun op layer =>
    let Uloc := unroundedLocalLayerUnitary circ.b layer
    Uloc * op * Ulocᴴ) op0

/-- Ring-size-independent two-block sum `∑ x : Fin b, unroundedLocalCircConj circ circ.layers op0(x)`. -/
def unroundedLocalEdgeSum (spec : SpinChainSpec) (circ : UnroundedPeriodicCircuit spec) :
    LocalObs (spec.d * spec.d) (2 * circ.b) :=
  let S := (circ.layers.map (·.maxGateLen)).sum
  ∑ x : Fin circ.b,
    unroundedLocalCircConj circ circ.layers
      (embedSubinterval (S + x.val) (by have := circ.hb_support; have := x.isLt; omega)
        (doubledInteraction spec))

/-- Helper: site arc `[base + lo, base + hi)` inside a ring of size `n`. -/
def intervalArc {n : ℕ} (hn : 0 < n) (base lo hi : ℕ) : Finset (Fin n) :=
  ringArc hn (base + lo) (hi - lo)

private theorem mem_intervalArc_of_le {n : ℕ} (hn : 0 < n) (base lo hi t : ℕ)
    (h1 : lo ≤ t) (h2 : t < hi) :
    ringSite n hn ⟨base % n, Nat.mod_lt _ hn⟩ t ∈ intervalArc hn base lo hi := by
  rw [intervalArc, mem_ringArc_iff]
  refine ⟨⟨t - lo, by omega⟩, ?_⟩
  apply Fin.ext
  simp only [ringSite, Nat.mod_add_mod]
  have : base + lo + (t - lo) = base + t := by omega
  rw [this]

/-- Exact single-layer causal-cone equivalence between `unroundedLayerUnitaryOnRing` on ANY ring
of size `n` (`3 * b ≤ n`, `b ∣ n`) and `unroundedLocalLayerUnitary b layer` embedded at `y * b`! -/
private theorem unroundedLayer_causal_cone_eq {dDbl period b n : ℕ}
    (hn : 0 < n) (hP : 1 ≤ period) (hb_pos : 1 ≤ b)
    (hpb : period ∣ b) (hbn : b ∣ n) (h3b : 3 * b ≤ n)
    (layer : UnroundedPeriodicGateLayer dDbl period)
    (y lo hi : ℕ) (hlo_le_hi : lo ≤ hi)
    (hlo_m : layer.maxGateLen ≤ lo) (hhi_m : hi + layer.maxGateLen ≤ 2 * b)
    (op : LocalObs dDbl (2 * b))
    (hsupp : SupportedOn (intervalArc hn (y * b) lo hi)
      (embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ op)) :
    let Uring := unroundedLayerUnitaryOnRing hn hP layer
    let Uloc := unroundedLocalLayerUnitary b layer
    Uring * embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ op * Uringᴴ =
      embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (Uloc * op * Ulocᴴ) ∧
    SupportedOn (intervalArc hn (y * b) (lo - layer.maxGateLen) (hi + layer.maxGateLen))
      (embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (Uloc * op * Ulocᴴ)) := by
  intro Uring Uloc
  have h2b_le_n : 2 * b ≤ n := by omega
  have hpn : period ∣ n := dvd_trans hpb hbn
  have hkb_eq : b / period * period = b := Nat.div_mul_cancel hpb
  have hkn_eq : n / period * period = n := Nat.div_mul_cancel hpn
  have h2kb_eq : 2 * b / period = 2 * (b / period) := Nat.mul_div_assoc 2 hpb
  let kb := b / period
  let kn := n / period
  have hkn_pos : 0 < kn := Nat.div_pos (Nat.le_of_dvd hn hpn) (by omega)
  have h2kb_le_kn : 2 * kb ≤ kn := by
    have h2 : (2 * kb) * period ≤ kn * period := by
      calc (2 * kb) * period = 2 * (kb * period) := by ring
        _ = 2 * b := by rw [hkb_eq]
        _ ≤ n := h2b_le_n
        _ = kn * period := hkn_eq.symm
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  let Lring := layer.toRingGateLayer hn hP hpn
  have hUring_eq : Uring = Lring.unitary := (layer.toRingGateLayer_unitary_eq hn hP hpn).symm
  -- Lift `Uloc` into the `n`-site ring as a `RingGateLayer` consisting of gates inside `[y*b, y*b + 2*b)`!
  let relQ : ℕ → ℕ := fun q => (q + kn - (y * kb) % kn) % kn
  let qOfRel : ℕ → ℕ := fun r => (r + (y * kb) % kn) % kn
  have hrel_mod : ∀ r, r < 2 * kb →
      (qOfRel r * period) % n = (y * b + r * period) % n := by
    intro r _
    have h1 : qOfRel r * period % n = ((r + (y * kb) % kn) * period) % n := by
      unfold qOfRel
      have hdiv := (Nat.div_add_mod' (r + (y * kb) % kn) kn).symm
      have hmul : (r + (y * kb) % kn) * period =
          ((r + (y * kb) % kn) / kn) * n + ((r + (y * kb) % kn) % kn) * period := by
        calc (r + (y * kb) % kn) * period
            = ((r + (y * kb) % kn) / kn * kn + (r + (y * kb) % kn) % kn) * period := by rw [← hdiv]
          _ = (r + (y * kb) % kn) / kn * (kn * period) + (r + (y * kb) % kn) % kn * period := by ring
          _ = _ := by rw [hkn_eq]
      rw [hmul, Nat.mul_add_mod_self_right]
    have h2 : ((y * kb) % kn) * period % n = (y * b) % n := by
      have hdiv := (Nat.div_add_mod' (y * kb) kn).symm
      have hmul : y * b = ((y * kb) / kn) * n + ((y * kb) % kn) * period := by
        calc y * b = y * (kb * period) := by rw [hkb_eq]
          _ = (y * kb) * period := by ring
          _ = ((y * kb) / kn * kn + (y * kb) % kn) * period := by rw [← hdiv]
          _ = (y * kb) / kn * (kn * period) + (y * kb) % kn * period := by ring
          _ = _ := by rw [hkn_eq]
      rw [hmul, Nat.mul_add_mod_self_right]
    rw [h1, Nat.add_mul, Nat.add_mod, h2, ← Nat.add_mod, Nat.add_comm (r * period)]
  -- Build a `RingGateLayer` for `embedOnRing (y*b) Uloc` using gates `(g, qOfRel r)` with `r * period + g.start + g.len ≤ 2 * b`!
  let locPairs := (layer.gates.flatMap (fun g =>
    (List.range (2 * b / period)).map (fun r => (g, r)))).filter
      (fun gr => decide (gr.2 * period + gr.1.start + gr.1.len ≤ 2 * b))
  have hP_le_n : period ≤ n := Nat.le_of_dvd hn hpn
  let mkRingGate (g : UnroundedPeriodicGate dDbl period) (q : ℕ) : RingGate dDbl n :=
    { start := q * period + g.start, len := g.len, hLen := g.hLen,
      hLenLe := le_trans g.hLenLe hP_le_n, U := g.U,
      hU_mul_conj := g.hU_mul_conj, hU_conj_mul := g.hU_conj_mul }
  have hUloc_embed : embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ Uloc =
      (locPairs.map (fun gr => (mkRingGate gr.1 (qOfRel gr.2)).mat hn)).prod := by
    unfold Uloc unroundedLocalLayerUnitary
    have hprod_embed : ∀ (ms : List (LocalObs dDbl (2 * b))),
        embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ ms.prod =
        (ms.map (embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩)).prod := by
      intro ms; induction ms with
      | nil => exact embedOnRing_one_sf hn _
      | cons M tl ih =>
        rw [List.prod_cons, List.map_cons, List.prod_cons, ← embedOnRing_mul_sf hn h2b_le_n, ih]
    rw [hprod_embed, List.map_map]
    congr 1
    refine List.map_congr_left (fun gr hgr => ?_)
    have hmem := List.mem_filter.mp hgr
    have hfit : gr.2 * period + gr.1.start + gr.1.len ≤ 2 * b := of_decide_eq_true hmem.2
    have hr_lt : gr.2 < 2 * kb := by
      obtain ⟨g, _, hrm⟩ := List.mem_flatMap.mp hmem.1
      obtain ⟨r, hr, heq⟩ := List.mem_map.mp hrm
      cases heq
      rw [h2kb_eq] at hr
      exact List.mem_range.mp hr
    simp only [Function.comp_apply, hfit, ↓reduceDIte]
    rw [embedOnRing_subinterval_sf hn h2b_le_n (y * b) (gr.2 * period + gr.1.start) hfit]
    unfold RingGate.mat mkRingGate
    congr 1; apply Fin.ext; dsimp only
    rw [← Nat.add_assoc, Nat.add_mod, ← hrel_mod gr.2 hr_lt, ← Nat.add_mod]
  -- Every gate in `Lring` whose arc intersects `intervalArc hn (y*b) lo hi` appears in `locPairs`!
  have hgate_arc_in_cone : ∀ (g : UnroundedPeriodicGate dDbl period) (q : ℕ),
      g ∈ layer.gates → q < kn →
      ¬ Disjoint (ringArc hn (q * period + g.start) g.len) (intervalArc hn (y * b) lo hi) →
      let r := relQ q
      r < 2 * kb ∧
      r * period + g.start + g.len ≤ 2 * b ∧
      qOfRel r = q ∧
      ringArc hn (q * period + g.start) g.len ⊆
        intervalArc hn (y * b) (lo - layer.maxGateLen) (hi + layer.maxGateLen) := by
    intro g q hg hq hhit r
    have hglen : g.len ≤ layer.maxGateLen := layer.gate_len_le_maxGateLen hg
    rw [Finset.not_disjoint_iff] at hhit
    obtain ⟨x, hxG, hxI⟩ := hhit
    obtain ⟨i, hi_eq⟩ := (mem_ringArc_iff hn _ _ x).mp hxG
    obtain ⟨j, hj_eq⟩ := (mem_ringArc_iff hn _ _ x).mp hxI
    have hqOfRel : qOfRel r = q := by
      unfold qOfRel r relQ
      have h1 : (y * kb) % kn < kn := Nat.mod_lt _ hkn_pos
      have h2 : (q + kn - (y * kb) % kn + (y * kb) % kn) % kn = q % kn := by
        have : q + kn - (y * kb) % kn + (y * kb) % kn = q + kn := by omega
        rw [this, Nat.add_mod_right]
      rw [Nat.mod_add_mod, h2, Nat.mod_eq_of_lt hq]
    -- Relative offset of `q * period + g.start + i` from `y * b` mod `n`:
    have hsite_eq : (q * period + g.start + i.val) % n = (y * b + lo + j.val) % n := by
      have hv := congrArg Fin.val (hi_eq.trans hj_eq.symm)
      simpa only [ringSite, Nat.mod_add_mod] using hv
    have hr_lt_kn : r < kn := Nat.mod_lt _ hkn_pos
    have hrel_shift : (r * period + g.start + i.val) % n = (lo + j.val) % n := by
      have hq_mod : (q * period) % n = (y * b + r * period) % n := by
        have h1 := congrArg (fun a => (a * period) % n) hqOfRel.symm
        -- Direct modular identity for `qOfRel r = q`:
        have hdiv1 := (Nat.div_add_mod' (r + (y * kb) % kn) kn).symm
        have hm1 : (r + (y * kb) % kn) * period =
            ((r + (y * kb) % kn) / kn) * n + q * period := by
          calc (r + (y * kb) % kn) * period
              = ((r + (y * kb) % kn) / kn * kn + (r + (y * kb) % kn) % kn) * period := by rw [← hdiv1]
            _ = (r + (y * kb) % kn) / kn * (kn * period) + qOfRel r * period := by ring
            _ = _ := by rw [hkn_eq, hqOfRel]
        have hdiv2 := (Nat.div_add_mod' (y * kb) kn).symm
        have hm2 : y * b = ((y * kb) / kn) * n + ((y * kb) % kn) * period := by
          calc y * b = y * (kb * period) := by rw [hkb_eq]
            _ = (y * kb) * period := by ring
            _ = ((y * kb) / kn * kn + (y * kb) % kn) * period := by rw [← hdiv2]
            _ = (y * kb) / kn * (kn * period) + (y * kb) % kn * period := by ring
            _ = _ := by rw [hkn_eq]
        have h3 : (q * period) % n = ((r + (y * kb) % kn) * period) % n := by
          rw [hm1, Nat.mul_add_mod_self_right]
        rw [h3, Nat.add_mul, Nat.add_mod, show ((y * kb) % kn * period) % n = (y * b) % n by
          rw [hm2, Nat.mul_add_mod_self_right], ← Nat.add_mod, Nat.add_comm (r * period)]
      have hLHS : (y * b + (r * period + g.start + i.val)) % n = (q * period + g.start + i.val) % n := by
        calc (y * b + (r * period + g.start + i.val)) % n
            = ((y * b + r * period) + (g.start + i.val)) % n := by ring_nf
          _ = (((y * b + r * period) % n) + (g.start + i.val)) % n := by rw [Nat.mod_add_mod]
          _ = (((q * period) % n) + (g.start + i.val)) % n := by rw [hq_mod]
          _ = (q * period + g.start + i.val) % n := by rw [Nat.mod_add_mod, Nat.add_assoc]
      have hRHS : (y * b + (lo + j.val)) % n = (y * b + lo + j.val) % n := by rw [Nat.add_assoc]
      have heq_add : (y * b + (r * period + g.start + i.val)) % n = (y * b + (lo + j.val)) % n :=
        hLHS.trans (hsite_eq.trans hRHS.symm)
      exact nat_mod_add_cancel_sf hn heq_add
    have hlo_j_lt : lo + j.val < 2 * b := by have := j.isLt; omega
    have hlo_j_lt_n : lo + j.val < n := lt_of_lt_of_le hlo_j_lt h2b_le_n
    rw [Nat.mod_eq_of_lt hlo_j_lt_n] at hrel_shift
    have hrP_lt_n : r * period < n := by
      calc r * period < kn * period := Nat.mul_lt_mul_of_pos_right hr_lt_kn (by omega)
        _ = n := hkn_eq
    have hgs_i_lt : g.start + i.val < 2 * period := by
      have := g.hStart; have := i.isLt; have := g.hLenLe; omega
    -- `r * period + g.start + i.val` cannot wrap past `n` without landing `< g.start + i.val < lo`?
    -- Wait: if it wraps past `n`, then `r * period + g.start + i.val - n = lo + j.val`, so
    -- `r * period ≥ n - (g.start + i.val) + lo ≥ n - 2 * period + lo` -> actually `r * period + g.start + i.val < n + 2 * period`.
    -- Even better: `r * period + g.start + i.val < n` because `r ≤ kn - 1` so `r * period ≤ n - period`,
    -- and if `r * period + g.start + i.val ≥ n`, then `r * period + g.start + i.val - n < g.start + i.val - period < i.val < g.len ≤ layer.maxGateLen ≤ lo`!!
    -- OH!! THAT'S SO CLEAN! Check:
    -- Since `r ≤ kn - 1`, `r * period + period ≤ kn * period = n`.
    -- Since `g.start < period`, `r * period + g.start < n`.
    -- Therefore `r * period + g.start + i.val < n + i.val < n + g.len ≤ n + layer.maxGateLen ≤ n + lo`!
    -- So it CANNOT wrap past `n` and equal `lo + j.val ≥ lo`!!
    have hno_wrap : r * period + g.start + i.val < n := by
      by_contra hge; push_neg at hge
      have hr_le : (r + 1) * period ≤ n := by
        calc (r + 1) * period ≤ kn * period := Nat.mul_le_mul_right period hr_lt_kn
          _ = n := hkn_eq
      have hstart_lt : r * period + g.start < n := by
        have := g.hStart; nlinarith
      have hsum_lt : r * period + g.start + i.val < n + lo := by
        have := i.isLt; omega
      have hmod : (r * period + g.start + i.val) % n = r * period + g.start + i.val - n := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hrel_shift
      omega
    rw [Nat.mod_eq_of_lt hno_wrap] at hrel_shift
    have hfit : r * period + g.start + g.len ≤ 2 * b := by
      have := i.isLt; have := j.isLt; omega
    have hr_lt_2kb : r < 2 * kb := by
      have hmul : r * period < (2 * kb) * period := by
        calc r * period < 2 * b := by have := g.hLen; omega
          _ = 2 * (kb * period) := by rw [hkb_eq]
          _ = (2 * kb) * period := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    refine ⟨hr_lt_2kb, hfit, hqOfRel, ?_⟩
    intro z hz
    obtain ⟨t, rfl⟩ := (mem_ringArc_iff hn _ _ z).mp hz
    have hsite_t : ringSite n hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ t.val =
        ringSite n hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (r * period + g.start + t.val) := by
      apply Fin.ext; simp only [ringSite, Nat.mod_add_mod]
      rw [← hqOfRel]
      have hrm := hrel_mod r hr_lt_2kb
      calc (qOfRel r * period + g.start + t.val) % n
          = ((qOfRel r * period) % n + (g.start + t.val)) % n := by rw [Nat.mod_add_mod, Nat.add_assoc]
        _ = ((y * b + r * period) % n + (g.start + t.val)) % n := by rw [hrm]
        _ = (y * b + (r * period + g.start + t.val)) % n := by rw [Nat.mod_add_mod]; ring_nf
    rw [hsite_t]
    apply mem_intervalArc_of_le hn (y * b) (lo - layer.maxGateLen) (hi + layer.maxGateLen)
    · have := i.isLt; omega
    · have := t.isLt; have := j.isLt; omega
  -- Build `Lloc : RingGateLayer dDbl n hn` from `locRingGates` and compare via `ringGateLayer_conj_eq_of_agreesOnRegion`!
  let locRingGates : List (RingGate dDbl n) :=
    locPairs.map (fun gr => mkRingGate gr.1 (qOfRel gr.2))
  have hloc_disj : locRingGates.Pairwise (fun a b => Disjoint (a.arc hn) (b.arc hn)) := by
    rw [List.pairwise_map]
    apply List.Pairwise.filter
    rw [List.pairwise_flatMap]
    refine ⟨fun g _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {r₁ r₂} hr₁ hr₂ hlt => ?_) List.pairwise_lt_range
      have hr1' : r₁ < kn := lt_of_lt_of_le (by rw [h2kb_eq] at hr₁; exact List.mem_range.mp hr₁) h2kb_le_kn
      have hr2' : r₂ < kn := lt_of_lt_of_le (by rw [h2kb_eq] at hr₂; exact List.mem_range.mp hr₂) h2kb_le_kn
      have hrel_inv : ∀ r < kn, relQ (qOfRel r) = r := by
        intro r hr
        unfold relQ qOfRel
        set s := (y * kb) % kn
        have h1 : s < kn := Nat.mod_lt _ hkn_pos
        by_cases hc : r + s < kn
        · rw [Nat.mod_eq_of_lt hc]
          have : r + s + kn - s = r + kn := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have hinner : (r + s) % kn = r + s - kn := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hinner]
          have : r + s - kn + kn - s = r := by omega
          rw [this, Nat.mod_eq_of_lt hr]
      have hqne : qOfRel r₁ ≠ qOfRel r₂ := by
        intro heq
        have := congrArg relQ heq
        rw [hrel_inv r₁ hr1', hrel_inv r₂ hr2'] at this
        omega
      exact unroundedGate_disj_same hn hP hpn g (Nat.mod_lt _ hkn_pos) (Nat.mod_lt _ hkn_pos) hqne
    · refine List.Pairwise.imp (fun {g₁ g₂} hd => ?_) layer.hDisjoint
      intro a ha b hb
      obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨r₂, _, rfl⟩ := List.mem_map.mp hb
      exact unroundedGate_disj_diff hn hpn hd (qOfRel r₁) (qOfRel r₂)
  let Lloc : RingGateLayer dDbl n hn := ⟨locRingGates, hloc_disj⟩
  have hLloc_unitary : Lloc.unitary = embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ Uloc := by
    rw [hUloc_embed]; unfold RingGateLayer.unitary Lloc locRingGates; rw [List.map_map]; rfl
  have hnodup_of_disj : ∀ (L : RingGateLayer dDbl n hn),
      (L.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) (intervalArc hn (y * b) lo hi)))).Nodup := by
    intro L
    refine List.Pairwise.imp (fun {a b} hd heq => ?_) (L.hDisjoint.filter _)
    subst heq
    have hne : ringSite n hn ⟨a.start % n, Nat.mod_lt _ hn⟩ 0 ∈ a.arc hn :=
      (mem_ringArc_iff hn _ _ _).mpr ⟨⟨0, a.hLen⟩, rfl⟩
    exact Finset.disjoint_left.mp hd hne hne
  have hagree : Lring.AgreesOnRegion Lloc (intervalArc hn (y * b) lo hi) := by
    unfold RingGateLayer.AgreesOnRegion
    rw [List.perm_ext_iff_of_nodup (hnodup_of_disj Lring) (hnodup_of_disj Lloc)]
    intro rg
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hrg, hhit⟩
      refine ⟨?_, hhit⟩
      unfold Lring UnroundedPeriodicGateLayer.toRingGateLayer at hrg
      dsimp only at hrg
      obtain ⟨g, hg, hqmem⟩ := List.mem_flatMap.mp hrg
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hqmem
      have hq_lt : q < kn := List.mem_range.mp hq
      obtain ⟨hr_lt, hfit, hqeq, _⟩ := hgate_arc_in_cone g q hg hq_lt hhit
      change mkRingGate g q ∈ locRingGates
      rw [List.mem_map]
      refine ⟨(g, relQ q), List.mem_filter.mpr ⟨?_, decide_eq_true hfit⟩, by rw [hqeq]⟩
      rw [List.mem_flatMap]
      refine ⟨g, hg, List.mem_map.mpr ⟨relQ q, ?_, rfl⟩⟩
      rw [h2kb_eq]; exact List.mem_range.mpr hr_lt
    · rintro ⟨hrg, hhit⟩
      refine ⟨?_, hhit⟩
      obtain ⟨gr, hgr, rfl⟩ := List.mem_map.mp hrg
      have hgr1 := (List.mem_filter.mp hgr).1
      obtain ⟨g, hg, hrm⟩ := List.mem_flatMap.mp hgr1
      obtain ⟨r, _, heq⟩ := List.mem_map.mp hrm
      cases heq
      unfold Lring UnroundedPeriodicGateLayer.toRingGateLayer
      dsimp only
      rw [List.mem_flatMap]
      exact ⟨g, hg, List.mem_map.mpr ⟨qOfRel r, List.mem_range.mpr (Nat.mod_lt _ hkn_pos), rfl⟩⟩
  have heq := (ringGateLayer_conj_eq_of_agreesOnRegion Lring Lloc (intervalArc hn (y * b) lo hi)
    (intervalArc hn (y * b) lo hi) (Finset.Subset.refl _) hagree _ hsupp).1
  have hmain : Uring * embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ op * Uringᴴ =
      embedOnRing hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (Uloc * op * Ulocᴴ) := by
    rw [hUring_eq, heq, hLloc_unitary, embedOnRing_conjTranspose_sf,
      embedOnRing_mul_sf hn h2b_le_n, embedOnRing_mul_sf hn h2b_le_n]
  refine ⟨hmain, ?_⟩
  rw [← hmain, hUring_eq]
  have hcone := (ringGateLayer_conj_lightCone Lring (intervalArc hn (y * b) lo hi) _ hsupp).2
  refine supportedOn_mono ?_ hcone
  intro z hz
  unfold RingGateLayer.propagateSupport at hz
  rcases Finset.mem_union.mp hz with hzA | hzG
  · obtain ⟨j, rfl⟩ := (mem_ringArc_iff hn _ _ z).mp hzA
    have hsite : ringSite n hn ⟨(y * b + lo) % n, Nat.mod_lt _ hn⟩ j.val =
        ringSite n hn ⟨(y * b) % n, Nat.mod_lt _ hn⟩ (lo + j.val) := by
      apply Fin.ext; simp only [ringSite, Nat.mod_add_mod, Nat.add_assoc]
    rw [hsite]
    exact mem_intervalArc_of_le hn (y * b) (lo - layer.maxGateLen) (hi + layer.maxGateLen)
      (lo + j.val) (by omega) (by have := j.isLt; omega)
  · rw [mem_foldr_union] at hzG
    obtain ⟨rg, hrg, hzrg⟩ := hzG
    have hrg' := List.mem_filter.mp hrg
    have hmem := hrg'.1
    have hhit : ¬ Disjoint (rg.arc hn) (intervalArc hn (y * b) lo hi) := of_decide_eq_true hrg'.2
    unfold Lring UnroundedPeriodicGateLayer.toRingGateLayer at hmem
    dsimp only at hmem
    obtain ⟨g, hg, hqmem⟩ := List.mem_flatMap.mp hmem
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hqmem
    exact (hgate_arc_in_cone g q hg (List.mem_range.mp hq) hhit).2.2.2 hzrg

/-- Multi-layer causal-cone & seam-free gate-locality theorem for `UnroundedPeriodicCircuit`:
1. Conjugating `embedOnRing hn (y * b + S + x) (doubledInteraction spec)` by
   `unroundedCircuitUnitaryOnRing circ n hn` equals `embedOnRing hn (y * b) (unroundedLocalCircConj ...)`.
2. For ANY `V_layers : List (RingGateLayer dDbl n hn)` of length `circ.layers.length` whose
   `ℓ`-th layer agrees with `(circ.layers[ℓ]).toRingGateLayer` on `intervalArc hn (y * b) 0 (2 * circ.b)`,
   conjugating by `ringCircuitUnitary V_layers` gives the **EXACT SAME** operator! -/
theorem unroundedCircuit_causal_cone_and_seamFree_eq {spec : SpinChainSpec}
    (circ : UnroundedPeriodicCircuit spec) (n : ℕ) (hn : 0 < n)
    (hbn : circ.b ∣ n) (h3b : 3 * circ.b ≤ n) (y : ℕ) (x : Fin circ.b)
    (V_layers : List (RingGateLayer (spec.d * spec.d) n hn))
    (hlen : V_layers.length = circ.layers.length)
    (hagree : ∀ (ℓ : ℕ) (hℓV : ℓ < V_layers.length) (hℓc : ℓ < circ.layers.length),
      (V_layers[ℓ]).AgreesOnRegion
        ((circ.layers[ℓ]).toRingGateLayer hn circ.hPeriod (dvd_trans circ.hb_dvd hbn))
        (intervalArc hn (y * circ.b) 0 (2 * circ.b))) :
    let S := (circ.layers.map (·.maxGateLen)).sum
    let op0 : LocalObs (spec.d * spec.d) (2 * circ.b) :=
      embedSubinterval (S + x.val) (by have := circ.hb_support; have := x.isLt; omega)
        (doubledInteraction spec)
    let term := embedOnRing hn ⟨(y * circ.b + S + x.val) % n, Nat.mod_lt _ hn⟩ (doubledInteraction spec)
    ringCircuitUnitary V_layers * term * (ringCircuitUnitary V_layers)ᴴ =
      embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ (unroundedLocalCircConj circ circ.layers op0) := by
  intro S op0 term
  have h2b_le_n : 2 * circ.b ≤ n := by omega
  have hpn : circ.period ∣ n := dvd_trans circ.hb_dvd hbn
  have hgen : ∀ (vls : List (RingGateLayer (spec.d * spec.d) n hn))
      (cls : List (UnroundedPeriodicGateLayer (spec.d * spec.d) circ.period)),
      vls.length = cls.length →
      (∀ (ℓ : ℕ) (h1 : ℓ < vls.length) (h2 : ℓ < cls.length),
        (vls[ℓ]).AgreesOnRegion ((cls[ℓ]).toRingGateLayer hn circ.hPeriod hpn)
          (intervalArc hn (y * circ.b) 0 (2 * circ.b))) →
      ∀ (lo hi : ℕ), lo ≤ hi →
        (cls.map (·.maxGateLen)).sum ≤ lo →
        hi + (cls.map (·.maxGateLen)).sum ≤ 2 * circ.b →
        ∀ (op : LocalObs (spec.d * spec.d) (2 * circ.b)),
          SupportedOn (intervalArc hn (y * circ.b) lo hi)
            (embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ op) →
          ∀ (acc : LocalObs (spec.d * spec.d) n),
            acc * term * accᴴ = embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ op →
            let Ures := vls.foldl (fun a L => L.unitary * a) acc
            Ures * term * Uresᴴ =
              embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ (unroundedLocalCircConj circ cls op) := by
    intro vls
    induction vls with
    | nil =>
      intro cls hlen _ _ _ _ _ _ _ _ _ hacc
      cases cls with
      | nil => exact hacc
      | cons _ _ => simp at hlen
    | cons vl vtl ih =>
      intro cls hlen hagr lo hi hlo_hi hlo_m hhi_m op hsupp acc hacc
      cases cls with
      | nil => simp at hlen
      | cons cl ctl =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.map_cons, List.sum_cons] at hlo_m hhi_m
        have hstep := unroundedLayer_causal_cone_eq hn circ.hPeriod circ.hb_pos circ.hb_dvd hbn h3b
          cl y lo hi hlo_hi (by omega) (by omega) op hsupp
        have hsub : intervalArc hn (y * circ.b) lo hi ⊆ intervalArc hn (y * circ.b) 0 (2 * circ.b) := by
          intro z hz
          obtain ⟨j, rfl⟩ := (mem_ringArc_iff hn _ _ z).mp hz
          have hsite : ringSite n hn ⟨(y * circ.b + lo) % n, Nat.mod_lt _ hn⟩ j.val =
              ringSite n hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ (lo + j.val) := by
            apply Fin.ext; simp only [ringSite, Nat.mod_add_mod, Nat.add_assoc]
          rw [hsite]
          exact mem_intervalArc_of_le hn (y * circ.b) 0 (2 * circ.b) (lo + j.val) (Nat.zero_le _)
            (by have := j.isLt; omega)
        have hagr0 := hagr 0 (Nat.succ_pos _) (Nat.succ_pos _)
        have hVeq := (ringGateLayer_conj_eq_of_agreesOnRegion vl
          (cl.toRingGateLayer hn circ.hPeriod hpn) (intervalArc hn (y * circ.b) 0 (2 * circ.b))
          (intervalArc hn (y * circ.b) lo hi) hsub hagr0 _ hsupp).1
        rw [cl.toRingGateLayer_unitary_eq hn circ.hPeriod hpn] at hVeq
        simp only [List.foldl_cons, unroundedLocalCircConj]
        refine ih ctl hlen (fun ℓ h1 h2 => hagr (ℓ + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
          (lo - cl.maxGateLen) (hi + cl.maxGateLen) (by omega) (by omega) (by omega)
          (unroundedLocalLayerUnitary circ.b cl * op * (unroundedLocalLayerUnitary circ.b cl)ᴴ)
          hstep.2 (vl.unitary * acc) ?_
        rw [Matrix.conjTranspose_mul]
        calc vl.unitary * acc * term * (accᴴ * vl.unitaryᴴ)
            = vl.unitary * (acc * term * accᴴ) * vl.unitaryᴴ := by simp [Matrix.mul_assoc]
          _ = vl.unitary * embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ op * vl.unitaryᴴ := by rw [hacc]
          _ = unroundedLayerUnitaryOnRing hn circ.hPeriod cl *
                embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ op *
                (unroundedLayerUnitaryOnRing hn circ.hPeriod cl)ᴴ := hVeq
          _ = embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩
                (unroundedLocalLayerUnitary circ.b cl * op * (unroundedLocalLayerUnitary circ.b cl)ᴴ) := hstep.1
  have hbase : (1 : LocalObs (spec.d * spec.d) n) * term * (1 : LocalObs (spec.d * spec.d) n)ᴴ =
      embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ op0 := by
    simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    have hsub := embedOnRing_subinterval_sf hn h2b_le_n (y * circ.b) (S + x.val)
      (by have := circ.hb_support; have := x.isLt; omega) (doubledInteraction spec)
    simpa [op0, term, Nat.add_assoc] using hsub.symm
  have hsupp0 : SupportedOn (intervalArc hn (y * circ.b) (S + x.val) (S + x.val + spec.r))
      (embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ op0) := by
    have hbase' : term = embedOnRing hn ⟨(y * circ.b) % n, Nat.mod_lt _ hn⟩ op0 := by
      simpa only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using hbase
    rw [← hbase']
    have hsub : S + x.val + spec.r - (S + x.val) = spec.r := by omega
    have harc : intervalArc hn (y * circ.b) (S + x.val) (S + x.val + spec.r) =
        ringArc hn (y * circ.b + S + x.val) spec.r := by
      unfold intervalArc; rw [hsub, Nat.add_assoc]
    rw [harc]
    exact embedOnRing_supportedOn hn (y * circ.b + S + x.val) (doubledInteraction spec)
  exact hgen V_layers circ.layers hlen hagree (S + x.val) (S + x.val + spec.r) (by omega)
    (by omega) (by have := circ.hb_support; have := x.isLt; omega) op0 hsupp0 1 hbase

/-! ### Part 6: Off-Window Backward Light-Cone Protection & Exact `windowOp` Recovery -/

/-- `R`-neighborhood of the aligned `m`-block window `W = [w0 * b, (w0 + m) * b)` inside `Fin (b * Lblocks)`. -/
def windowNeighborhood (b Lblocks m w0 R : ℕ) : Finset (Fin (b * Lblocks)) :=
  Finset.univ.filter (fun k => w0 * b - R ≤ k.val ∧ k.val < (w0 + m) * b + R)

/-- Backward light-cone protection for ANY off-window site `z = (y * b + S + x) % L`:
as long as each layer of `V_layers` agrees with `circ.layers` on `[(w0 - 1) * b, (w0 + m + 1) * b)`,
no gate of `V_layers` (even arbitrary seam gates outside that region!) can propagate an
off-window term into the aligned `m`-block window `W`! -/
theorem offWindow_term_supported_disjoint {spec : SpinChainSpec}
    (circ : UnroundedPeriodicCircuit spec) (Lblocks m w0 : ℕ)
    (hm : 2 ≤ m) (hw0_lo : 1 ≤ w0) (hw0_hi : w0 + m + 1 ≤ Lblocks)
    (V_layers : List (RingGateLayer (spec.d * spec.d) (circ.b * Lblocks)
      (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos) (by omega))))
    (hlen : V_layers.length = circ.layers.length)
    (hagree : ∀ (ℓ : ℕ) (hℓV : ℓ < V_layers.length) (hℓc : ℓ < circ.layers.length),
      let hL : 0 < circ.b * Lblocks := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos) (by omega)
      (V_layers[ℓ]).AgreesOnRegion
        ((circ.layers[ℓ]).toRingGateLayer hL circ.hPeriod (dvd_trans circ.hb_dvd ⟨Lblocks, rfl⟩))
        (windowNeighborhood circ.b Lblocks m w0 circ.b))
    (y : Fin Lblocks) (hy_off : y.val + 1 < w0 ∨ w0 + m ≤ y.val) (x : Fin circ.b) :
    let hL : 0 < circ.b * Lblocks := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos) (by omega)
    let S := (circ.layers.map (·.maxGateLen)).sum
    let term := embedOnRing hL ⟨(y.val * circ.b + S + x.val) % (circ.b * Lblocks), Nat.mod_lt _ hL⟩
      (doubledInteraction spec)
    ∃ A : Finset (Fin (circ.b * Lblocks)),
      Disjoint A (alignedWindowSites circ.b Lblocks m w0) ∧
      SupportedOn A (ringCircuitUnitary V_layers * term * (ringCircuitUnitary V_layers)ᴴ) := by
  intro hL S term
  have hb_pos : 0 < circ.b := Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos
  have hS_lt_b : 2 * S < circ.b := by have := circ.hb_support; omega
  have hL_eq : Lblocks * circ.b = circ.b * Lblocks := Nat.mul_comm Lblocks circ.b
  have hpn : circ.period ∣ circ.b * Lblocks := dvd_trans circ.hb_dvd ⟨Lblocks, rfl⟩
  -- Helper: any gate `g` of length `≤ m_ℓ` (`m_ℓ + R' ≤ S`) hitting `windowNeighborhood ... R'`
  -- has its entire arc contained inside `windowNeighborhood ... (R' + m_ℓ)`!
  have hgate_expand : ∀ (g : RingGate (spec.d * spec.d) (circ.b * Lblocks)) (R' mL : ℕ),
      R' + mL ≤ S → g.len ≤ mL →
      ¬ Disjoint (g.arc hL) (windowNeighborhood circ.b Lblocks m w0 R') →
      g.arc hL ⊆ windowNeighborhood circ.b Lblocks m w0 (R' + mL) := by
    intro g R' mL hRm hglen hhit
    rw [Finset.not_disjoint_iff] at hhit
    obtain ⟨u, huG, huN⟩ := hhit
    obtain ⟨i, rfl⟩ := (mem_ringArc_iff hL _ _ u).mp huG
    simp only [windowNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and, ringSite] at huN
    intro v hv
    obtain ⟨j, rfl⟩ := (mem_ringArc_iff hL _ _ v).mp hv
    simp only [windowNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and, ringSite]
    -- Compare `(g.start + j) % L` with `(g.start + i) % L`!
    let L := circ.b * Lblocks
    set a := (g.start % L + i.val) % L
    have ha_lo : w0 * circ.b - R' ≤ a := huN.1
    have ha_hi : a < (w0 + m) * circ.b + R' := huN.2
    have hL_ge_hi : (w0 + m) * circ.b + R' + mL ≤ L := by
      have h1 : (w0 + m + 1) * circ.b ≤ Lblocks * circ.b := Nat.mul_le_mul_right circ.b hw0_hi
      rw [Nat.add_mul, one_mul, hL_eq] at h1; omega
    have ha_ge_mL : mL ≤ a := by
      have h1 : circ.b ≤ w0 * circ.b := by
        simpa [one_mul] using Nat.mul_le_mul_right circ.b hw0_lo
      omega
    -- Show `(g.start % L + j.val) % L` is either `a + (j - i)` or `a - (i - j)`!
    by_cases hij : i.val ≤ j.val
    · have hstep : (g.start % L + j.val) % L = (a + (j.val - i.val)) % L := by
        have : g.start % L + j.val = (g.start % L + i.val) + (j.val - i.val) := by omega
        rw [this, ← Nat.mod_add_mod]
      have hlt : a + (j.val - i.val) < L := by have := j.isLt; omega
      change w0 * circ.b - (R' + mL) ≤ (g.start % L + j.val) % L ∧
        (g.start % L + j.val) % L < (w0 + m) * circ.b + (R' + mL)
      rw [hstep, Nat.mod_eq_of_lt hlt]
      have := j.isLt; constructor <;> omega
    · have hji : j.val < i.val := by omega
      have hsub_eq : (a - (i.val - j.val) + (i.val - j.val)) = a := by
        have := i.isLt; omega
      have hstep : (g.start % L + j.val) % L = a - (i.val - j.val) := by
        have h1 : ((g.start % L + j.val) % L + (i.val - j.val)) % L = a := by
          rw [Nat.mod_add_mod, show g.start % L + j.val + (i.val - j.val) = g.start % L + i.val by omega]
        set b := (g.start % L + j.val) % L
        have hbL : b < L := Nat.mod_lt _ hL
        have hd : i.val - j.val < mL := by have := i.isLt; omega
        by_cases hwrap : b + (i.val - j.val) < L
        · rw [Nat.mod_eq_of_lt hwrap] at h1; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
          -- Then `a = b + (i - j) - L < i - j < mL`, contradicting `mL ≤ a`!
          omega
      change w0 * circ.b - (R' + mL) ≤ (g.start % L + j.val) % L ∧
        (g.start % L + j.val) % L < (w0 + m) * circ.b + (R' + mL)
      rw [hstep]
      have := i.isLt; constructor <;> omega
  -- Inductive step over remaining layers `(vls, cls)`:
  have hind : ∀ (vls : List (RingGateLayer (spec.d * spec.d) (circ.b * Lblocks) hL))
      (cls : List (UnroundedPeriodicGateLayer (spec.d * spec.d) circ.period)),
      vls.length = cls.length →
      (cls.map (·.maxGateLen)).sum ≤ S →
      (∀ (ℓ : ℕ) (h1 : ℓ < vls.length) (h2 : ℓ < cls.length),
        (vls[ℓ]).AgreesOnRegion ((cls[ℓ]).toRingGateLayer hL circ.hPeriod hpn)
          (windowNeighborhood circ.b Lblocks m w0 circ.b)) →
      ∀ (A : Finset (Fin (circ.b * Lblocks))) (acc : LocalObs (spec.d * spec.d) (circ.b * Lblocks)),
        Disjoint A (windowNeighborhood circ.b Lblocks m w0 (cls.map (·.maxGateLen)).sum) →
        SupportedOn A (acc * term * accᴴ) →
        let Ures := vls.foldl (fun a L => L.unitary * a) acc
        ∃ A' : Finset (Fin (circ.b * Lblocks)),
          Disjoint A' (alignedWindowSites circ.b Lblocks m w0) ∧
          SupportedOn A' (Ures * term * Uresᴴ) := by
    intro vls
    induction vls with
    | nil =>
      intro cls hlen _ _ A acc hdisj hsupp
      cases cls with
      | nil =>
        refine ⟨A, ?_, hsupp⟩
        have hW0 : alignedWindowSites circ.b Lblocks m w0 = windowNeighborhood circ.b Lblocks m w0 0 := by
          ext k; simp [alignedWindowSites, windowNeighborhood]
        simpa [hW0] using hdisj
      | cons _ _ => simp at hlen
    | cons vl vtl ih =>
      intro cls hlen hSsum hagr A acc hdisj hsupp
      cases cls with
      | nil => simp at hlen
      | cons cl ctl =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.map_cons, List.sum_cons] at hSsum hdisj
        set R' := (ctl.map (·.maxGateLen)).sum
        have hcone := (ringGateLayer_conj_lightCone vl A (acc * term * accᴴ) hsupp).2
        have hdisj' : Disjoint (vl.propagateSupport A) (windowNeighborhood circ.b Lblocks m w0 R') := by
          rw [Finset.disjoint_left]
          intro z hzP hzN
          unfold RingGateLayer.propagateSupport at hzP
          rcases Finset.mem_union.mp hzP with hzA | hzG
          · have hzN' : z ∈ windowNeighborhood circ.b Lblocks m w0 (cl.maxGateLen + R') := by
              simp only [windowNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hzN ⊢
              constructor <;> omega
            exact Finset.disjoint_left.mp hdisj hzA hzN'
          · rw [mem_foldr_union] at hzG
            obtain ⟨rg, hrg, hzrg⟩ := hzG
            have hrg' := List.mem_filter.mp hrg
            have hrg_mem : rg ∈ vl.gates := hrg'.1
            have hrg_hitA : ¬ Disjoint (rg.arc hL) A := of_decide_eq_true hrg'.2
            have hrg_hitNb : ¬ Disjoint (rg.arc hL) (windowNeighborhood circ.b Lblocks m w0 circ.b) := by
              rw [Finset.not_disjoint_iff]
              refine ⟨z, hzrg, ?_⟩
              simp only [windowNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and] at hzN ⊢
              constructor <;> omega
            have hrg_in_per : rg ∈ (cl.toRingGateLayer hL circ.hPeriod hpn).gates := by
              have hagr0 := hagr 0 (Nat.succ_pos _) (Nat.succ_pos _)
              have hmemL : rg ∈ vl.gates.filter (fun g => decide (¬ Disjoint (g.arc hL) (windowNeighborhood circ.b Lblocks m w0 circ.b))) :=
                List.mem_filter.mpr ⟨hrg_mem, decide_eq_true hrg_hitNb⟩
              exact (List.mem_filter.mp (hagr0.mem_iff.mp hmemL)).1
            have hglen : rg.len ≤ cl.maxGateLen := cl.toRingGateLayer_gate_len_le hL circ.hPeriod hpn hrg_in_per
            have hrg_hitNR' : ¬ Disjoint (rg.arc hL) (windowNeighborhood circ.b Lblocks m w0 R') :=
              Finset.not_disjoint_iff.mpr ⟨z, hzrg, hzN⟩
            have hsubN : rg.arc hL ⊆ windowNeighborhood circ.b Lblocks m w0 (R' + cl.maxGateLen) :=
              hgate_expand rg R' cl.maxGateLen (by omega) hglen hrg_hitNR'
            rw [Nat.add_comm R' cl.maxGateLen] at hsubN
            rw [Finset.not_disjoint_iff] at hrg_hitA
            obtain ⟨w, hwG, hwA⟩ := hrg_hitA
            exact Finset.disjoint_left.mp hdisj hwA (hsubN hwG)
        simp only [List.foldl_cons]
        refine ih ctl hlen (by omega)
          (fun ℓ h1 h2 => hagr (ℓ + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
          (vl.propagateSupport A) (vl.unitary * acc) hdisj' ?_
        rw [Matrix.conjTranspose_mul]
        simpa [Matrix.mul_assoc] using hcone
  -- Base case `A₀ = ringArc hL (y * b + S + x) spec.r` is disjoint from `windowNeighborhood ... S`!
  have hdisj0 : Disjoint (ringArc hL (y.val * circ.b + S + x.val) spec.r)
      (windowNeighborhood circ.b Lblocks m w0 S) := by
    rw [Finset.disjoint_left]
    intro z hzA hzN
    obtain ⟨j, rfl⟩ := (mem_ringArc_iff hL _ _ z).mp hzA
    simp only [windowNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and, ringSite, Nat.mod_add_mod] at hzN
    have hlo := hzN.1
    have hhi := hzN.2
    have hrb : spec.r + 2 * S < circ.b := circ.hb_support
    have hx := x.isLt
    have hj := j.isLt
    rcases hy_off with hleft | hright
    · have hsum_lt : y.val * circ.b + S + x.val + j.val < w0 * circ.b - S := by
        have h1 : (y.val + 2) * circ.b ≤ w0 * circ.b := Nat.mul_le_mul_right circ.b (by omega)
        have h2 : (y.val + 2) * circ.b = y.val * circ.b + 2 * circ.b := by ring
        omega
      have hltL : y.val * circ.b + S + x.val + j.val < circ.b * Lblocks := by
        have h1 : w0 * circ.b ≤ Lblocks * circ.b := Nat.mul_le_mul_right circ.b (by omega)
        rw [hL_eq] at h1; omega
      rw [Nat.mod_eq_of_lt hltL] at hlo
      omega
    · have hsum_ge : (w0 + m) * circ.b + S ≤ y.val * circ.b + S + x.val + j.val := by
        have h1 : (w0 + m) * circ.b ≤ y.val * circ.b := Nat.mul_le_mul_right circ.b hright
        omega
      by_cases hltL : y.val * circ.b + S + x.val + j.val < circ.b * Lblocks
      · rw [Nat.mod_eq_of_lt hltL] at hhi
        omega
      · have hsum_lt2 : y.val * circ.b + S + x.val + j.val < circ.b * Lblocks + (w0 * circ.b - S) := by
          have h1 : y.val * circ.b + circ.b ≤ circ.b * Lblocks := by
            have ha := Nat.mul_le_mul_right circ.b y.isLt
            rw [Nat.succ_mul, hL_eq] at ha; exact ha
          have h2 : circ.b ≤ w0 * circ.b := by
            simpa [one_mul] using Nat.mul_le_mul_right circ.b hw0_lo
          omega
        have hw0_le_L : w0 * circ.b ≤ circ.b * Lblocks := by
          rw [← hL_eq]; exact Nat.mul_le_mul_right circ.b (by omega)
        have hmod : (y.val * circ.b + S + x.val + j.val) % (circ.b * Lblocks) =
            y.val * circ.b + S + x.val + j.val - circ.b * Lblocks := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hlo
        omega
  have hsupp0 : SupportedOn (ringArc hL (y.val * circ.b + S + x.val) spec.r)
      ((1 : LocalObs (spec.d * spec.d) (circ.b * Lblocks)) * term * 1ᴴ) := by
    simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    exact embedOnRing_supportedOn hL (y.val * circ.b + S + x.val) (doubledInteraction spec)
  exact hind V_layers circ.layers hlen le_rfl hagree _ 1 hdisj0 hsupp0

/-- Helper: block-level compression of a two-block edge `a` at `y = w0 - 1` yields `leftVacuumCompress`. -/
private theorem blockWindowPad_leftEdge {D Lblocks m : ℕ} (hD : 0 < D) (hm : 2 ≤ m)
    (w0 : ℕ) (hw0_lo : 1 ≤ w0) (hw0_hi : w0 + m + 1 ≤ Lblocks)
    (a : LocalObs D 2) :
    let hLb : 0 < Lblocks := by omega
    let pad := blockWindowPad (Lblocks := Lblocks) (m := m) hD w0 (by omega)
    (embedOnRing hLb ⟨w0 - 1, by omega⟩ a).submatrix pad pad =
      embedSubinterval 0 (Nat.le_trans (Nat.le_succ 1) hm) (leftVacuumCompress hD a) := by
  intro hLb pad
  ext σ τ
  simp only [Matrix.submatrix_apply, embedOnRing, embedSubinterval, leftVacuumCompress]
  have h0 : ringSite Lblocks hLb ⟨w0 - 1, by omega⟩ 0 = ⟨w0 - 1, by omega⟩ := by
    apply Fin.ext; simp [ringSite, Nat.mod_eq_of_lt (by omega : w0 - 1 < Lblocks)]
  have h1 : ringSite Lblocks hLb ⟨w0 - 1, by omega⟩ 1 = ⟨w0, by omega⟩ := by
    apply Fin.ext; simp [ringSite, show w0 - 1 + 1 = w0 by omega, Nat.mod_eq_of_lt (by omega : w0 < Lblocks)]
  have hiff :
      (∀ k : Fin Lblocks, (∀ j : Fin 2, ringSite Lblocks hLb ⟨w0 - 1, by omega⟩ j.val ≠ k) → pad σ k = pad τ k) ↔
      (∀ k : Fin m, (k.val < 0 ∨ 0 + 1 ≤ k.val) → σ k = τ k) := by
    constructor
    · intro hall k hk
      have hkw : w0 ≤ w0 + k.val ∧ w0 + k.val < w0 + m := ⟨by omega, by have := k.isLt; omega⟩
      have hne : ∀ j : Fin 2, ringSite Lblocks hLb ⟨w0 - 1, by omega⟩ j.val ≠ ⟨w0 + k.val, by have := k.isLt; omega⟩ := by
        intro j; fin_cases j
        · rw [h0]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · rw [h1]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hEq := hall ⟨w0 + k.val, by have := k.isLt; omega⟩ hne
      simp only [pad, blockWindowPad, hkw, ↓reduceDIte] at hEq
      have hfin : (⟨w0 + k.val - w0, by have := k.isLt; omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
      simpa [hfin] using hEq
    · intro hall k hkne
      by_cases hkw : w0 ≤ k.val ∧ k.val < w0 + m
      · have hk_gt : w0 < k.val := by
          have h1ne := hkne ⟨1, by norm_num⟩
          rw [h1] at h1ne
          have : w0 ≠ k.val := fun h => h1ne (Fin.ext h)
          omega
        simp only [pad, blockWindowPad, hkw, ↓reduceDIte]
        exact hall ⟨k.val - w0, by omega⟩ (Or.inr (by dsimp; omega))
      · simp [pad, blockWindowPad, hkw]
  by_cases h : ∀ k : Fin m, (k.val < 0 ∨ 0 + 1 ≤ k.val) → σ k = τ k
  · rw [if_pos (hiff.mpr h), if_pos h]
    congr 1 <;> funext j <;> fin_cases j
    · simp [h0, pad, blockWindowPad, show ¬ (w0 ≤ w0 - 1 ∧ w0 - 1 < w0 + m) by omega]
    · simp only [Fin.mk_one, h1, pad, blockWindowPad,
        show w0 ≤ w0 ∧ w0 < w0 + m by omega, ↓reduceDIte,
        show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]
      exact congrArg σ (Fin.ext (by dsimp; omega))
    · simp [h0, pad, blockWindowPad, show ¬ (w0 ≤ w0 - 1 ∧ w0 - 1 < w0 + m) by omega]
    · simp only [Fin.mk_one, h1, pad, blockWindowPad,
        show w0 ≤ w0 ∧ w0 < w0 + m by omega, ↓reduceDIte,
        show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]
      exact congrArg τ (Fin.ext (by dsimp; omega))
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-- Helper: block-level compression of an interior two-block edge `a` at `y = w0 + i` (`i : Fin (m - 1)`). -/
private theorem blockWindowPad_interiorEdge {D Lblocks m : ℕ} (hD : 0 < D)
    (w0 : ℕ) (hw0_hi : w0 + m + 1 ≤ Lblocks)
    (i : Fin (m - 1)) (a : LocalObs D 2) :
    let hLb : 0 < Lblocks := by omega
    let pad := blockWindowPad (Lblocks := Lblocks) (m := m) hD w0 (by omega)
    (embedOnRing hLb ⟨w0 + i.val, by have := i.isLt; omega⟩ a).submatrix pad pad =
      embedSubinterval i.val (window_edge_bound i) a := by
  intro hLb pad
  have hi := i.isLt
  ext σ τ
  simp only [Matrix.submatrix_apply, embedOnRing, embedSubinterval]
  have h0 : ringSite Lblocks hLb ⟨w0 + i.val, by omega⟩ 0 = ⟨w0 + i.val, by omega⟩ := by
    apply Fin.ext; simp [ringSite, Nat.mod_eq_of_lt (by omega : w0 + i.val < Lblocks)]
  have h1 : ringSite Lblocks hLb ⟨w0 + i.val, by omega⟩ 1 = ⟨w0 + i.val + 1, by omega⟩ := by
    apply Fin.ext; simp [ringSite, Nat.mod_eq_of_lt (by omega : w0 + i.val + 1 < Lblocks)]
  have hiff :
      (∀ k : Fin Lblocks, (∀ j : Fin 2, ringSite Lblocks hLb ⟨w0 + i.val, by omega⟩ j.val ≠ k) → pad σ k = pad τ k) ↔
      (∀ k : Fin m, (k.val < i.val ∨ i.val + 2 ≤ k.val) → σ k = τ k) := by
    constructor
    · intro hall k hk
      have hkw : w0 ≤ w0 + k.val ∧ w0 + k.val < w0 + m := ⟨by omega, by have := k.isLt; omega⟩
      have hne : ∀ j : Fin 2, ringSite Lblocks hLb ⟨w0 + i.val, by omega⟩ j.val ≠ ⟨w0 + k.val, by have := k.isLt; omega⟩ := by
        intro j; fin_cases j
        · rw [h0]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · rw [h1]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hEq := hall ⟨w0 + k.val, by have := k.isLt; omega⟩ hne
      simp only [pad, blockWindowPad, hkw, ↓reduceDIte] at hEq
      have hfin : (⟨w0 + k.val - w0, by have := k.isLt; omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
      simpa [hfin] using hEq
    · intro hall k hkne
      by_cases hkw : w0 ≤ k.val ∧ k.val < w0 + m
      · have hne0 : w0 + i.val ≠ k.val := fun h => hkne ⟨0, by norm_num⟩ (by rw [h0]; exact Fin.ext h)
        have hne1 : w0 + i.val + 1 ≠ k.val := fun h => hkne ⟨1, by norm_num⟩ (by rw [h1]; exact Fin.ext h)
        simp only [pad, blockWindowPad, hkw, ↓reduceDIte]
        exact hall ⟨k.val - w0, by omega⟩ (by dsimp; omega)
      · simp [pad, blockWindowPad, hkw]
  by_cases h : ∀ k : Fin m, (k.val < i.val ∨ i.val + 2 ≤ k.val) → σ k = τ k
  · rw [if_pos (hiff.mpr h), if_pos h]
    congr 1 <;> funext j <;> fin_cases j
    · simp only [Fin.zero_eta, h0, pad, blockWindowPad, show w0 ≤ w0 + i.val ∧ w0 + i.val < w0 + m by omega, ↓reduceDIte]
      exact congrArg σ (Fin.ext (by dsimp; omega))
    · simp only [Fin.mk_one, h1, pad, blockWindowPad, show w0 ≤ w0 + i.val + 1 ∧ w0 + i.val + 1 < w0 + m by omega, ↓reduceDIte]
      exact congrArg σ (Fin.ext (by dsimp; omega))
    · simp only [Fin.zero_eta, h0, pad, blockWindowPad, show w0 ≤ w0 + i.val ∧ w0 + i.val < w0 + m by omega, ↓reduceDIte]
      exact congrArg τ (Fin.ext (by dsimp; omega))
    · simp only [Fin.mk_one, h1, pad, blockWindowPad, show w0 ≤ w0 + i.val + 1 ∧ w0 + i.val + 1 < w0 + m by omega, ↓reduceDIte]
      exact congrArg τ (Fin.ext (by dsimp; omega))
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-- Helper: block-level compression of a two-block edge `a` at `y = w0 + m - 1` yields `rightVacuumCompress`. -/
private theorem blockWindowPad_rightEdge {D Lblocks m : ℕ} (hD : 0 < D) (hm : 2 ≤ m)
    (w0 : ℕ) (hw0_hi : w0 + m + 1 ≤ Lblocks)
    (a : LocalObs D 2) :
    let hLb : 0 < Lblocks := by omega
    let pad := blockWindowPad (Lblocks := Lblocks) (m := m) hD w0 (by omega)
    (embedOnRing hLb ⟨w0 + m - 1, by omega⟩ a).submatrix pad pad =
      embedSubinterval (m - 1) (window_right_bound hm) (rightVacuumCompress hD a) := by
  intro hLb pad
  ext σ τ
  simp only [Matrix.submatrix_apply, embedOnRing, embedSubinterval, rightVacuumCompress]
  have h0 : ringSite Lblocks hLb ⟨w0 + m - 1, by omega⟩ 0 = ⟨w0 + m - 1, by omega⟩ := by
    apply Fin.ext; simp [ringSite, Nat.mod_eq_of_lt (by omega : w0 + m - 1 < Lblocks)]
  have h1 : ringSite Lblocks hLb ⟨w0 + m - 1, by omega⟩ 1 = ⟨w0 + m, by omega⟩ := by
    apply Fin.ext; simp [ringSite, show w0 + m - 1 + 1 = w0 + m by omega, Nat.mod_eq_of_lt (by omega : w0 + m < Lblocks)]
  have hiff :
      (∀ k : Fin Lblocks, (∀ j : Fin 2, ringSite Lblocks hLb ⟨w0 + m - 1, by omega⟩ j.val ≠ k) → pad σ k = pad τ k) ↔
      (∀ k : Fin m, (k.val < m - 1 ∨ m - 1 + 1 ≤ k.val) → σ k = τ k) := by
    constructor
    · intro hall k hk
      have hkw : w0 ≤ w0 + k.val ∧ w0 + k.val < w0 + m := ⟨by omega, by have := k.isLt; omega⟩
      have hne : ∀ j : Fin 2, ringSite Lblocks hLb ⟨w0 + m - 1, by omega⟩ j.val ≠ ⟨w0 + k.val, by have := k.isLt; omega⟩ := by
        intro j; fin_cases j
        · rw [h0]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · rw [h1]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hEq := hall ⟨w0 + k.val, by have := k.isLt; omega⟩ hne
      simp only [pad, blockWindowPad, hkw, ↓reduceDIte] at hEq
      have hfin : (⟨w0 + k.val - w0, by have := k.isLt; omega⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
      simpa [hfin] using hEq
    · intro hall k hkne
      by_cases hkw : w0 ≤ k.val ∧ k.val < w0 + m
      · have hne0 : w0 + m - 1 ≠ k.val := fun h => hkne ⟨0, by norm_num⟩ (by rw [h0]; exact Fin.ext h)
        simp only [pad, blockWindowPad, hkw, ↓reduceDIte]
        exact hall ⟨k.val - w0, by omega⟩ (Or.inl (by dsimp; omega))
      · simp [pad, blockWindowPad, hkw]
  by_cases h : ∀ k : Fin m, (k.val < m - 1 ∨ m - 1 + 1 ≤ k.val) → σ k = τ k
  · rw [if_pos (hiff.mpr h), if_pos h]
    congr 1 <;> funext j <;> fin_cases j
    · simp only [Fin.zero_eta, h0, pad, blockWindowPad, show w0 ≤ w0 + m - 1 ∧ w0 + m - 1 < w0 + m by omega, ↓reduceIte]
      exact congrArg σ (Fin.ext (by dsimp; omega))
    · simp [h1, pad, blockWindowPad]
    · simp only [Fin.zero_eta, h0, pad, blockWindowPad, show w0 ≤ w0 + m - 1 ∧ w0 + m - 1 < w0 + m by omega, ↓reduceIte]
      exact congrArg τ (Fin.ext (by dsimp; omega))
    · simp [h1, pad, blockWindowPad]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-- Helper: `alignedWindowPad` factors through the block-to-site equivalence `eL` as `eL ∘ blockWindowPad`. -/
private theorem alignedWindowPad_eq_eL_comp {dDbl b Lblocks m : ℕ} (hdDbl : 0 < dDbl) (hb : 1 ≤ b)
    (w0 : ℕ) (hw : w0 + m ≤ Lblocks) (σ : Fin m → Fin (dDbl ^ b)) :
    let eL : (Fin Lblocks → Fin (dDbl ^ b)) ≃ (Fin (b * Lblocks) → Fin dDbl) :=
      (blockedConfigEquiv dDbl b Lblocks).trans
        (Equiv.arrowCongr (finCongr (Nat.mul_comm Lblocks b)) (Equiv.refl (Fin dDbl)))
    alignedWindowPad (dDbl := dDbl) (b := b) (Lblocks := Lblocks) (m := m) hdDbl w0 hw σ =
      eL (blockWindowPad (Nat.pow_pos hdDbl) w0 hw σ) := by
  intro eL
  have hb_pos : 0 < b := Nat.lt_of_lt_of_le Nat.zero_lt_one hb
  funext k
  have heL : eL (blockWindowPad (Nat.pow_pos hdDbl) w0 hw σ) k =
      (finFunctionFinEquiv (m := dDbl) (n := b)).symm
        (blockWindowPad (Nat.pow_pos hdDbl) w0 hw σ ⟨k.val / b, Nat.div_lt_of_lt_mul k.isLt⟩)
        ⟨k.val % b, Nat.mod_lt _ hb_pos⟩ := rfl
  rw [heL]
  unfold alignedWindowPad blockWindowPad
  by_cases hkw : w0 * b ≤ k.val ∧ k.val < (w0 + m) * b
  · have hdiv : w0 ≤ k.val / b ∧ k.val / b < w0 + m := by
      constructor
      · exact (Nat.le_div_iff_mul_le hb_pos).mpr hkw.1
      · exact (Nat.div_lt_iff_lt_mul hb_pos).mpr hkw.2
    simp only [hkw, hdiv]
    have hsub_div : (k.val - w0 * b) / b = k.val / b - w0 := by
      have : k.val = (k.val - w0 * b) + w0 * b := by omega
      conv_rhs => rw [this]
      rw [Nat.add_mul_div_right _ _ hb_pos]
      exact (Nat.add_sub_cancel _ w0).symm
    have hsub_mod : (k.val - w0 * b) % b = k.val % b := by
      have : k.val = (k.val - w0 * b) + w0 * b := by omega
      conv_rhs => rw [this]
      rw [Nat.add_mul_mod_self_right]
    change (finFunctionFinEquiv (m := dDbl) (n := b)).symm
      (σ ⟨(k.val - w0 * b) / b, _⟩) ⟨(k.val - w0 * b) % b, _⟩ =
      (finFunctionFinEquiv (m := dDbl) (n := b)).symm
        (σ ⟨k.val / b - w0, _⟩) ⟨k.val % b, _⟩
    exact congr (congrArg (fun x => (finFunctionFinEquiv (m := dDbl) (n := b)).symm (σ x))
      (Fin.ext hsub_div)) (Fin.ext hsub_mod)
  · have hndiv : ¬ (w0 ≤ k.val / b ∧ k.val / b < w0 + m) := by
      rintro ⟨h1, h2⟩
      exact hkw ⟨(Nat.le_div_iff_mul_le hb_pos).mp h1, (Nat.div_lt_iff_lt_mul hb_pos).mp h2⟩
    simp only [hkw, hndiv, ↓reduceDIte]
    rw [finFunctionFinEquiv_symm_zero_sf hdDbl]

/-- Helper: reindex `embedOnRing hLblocks y (computedUnroundedEdgeMatrix spec circ)` via `eL`. -/
private theorem reindex_eL_computedUnroundedEdge {spec : SpinChainSpec}
    (circ : UnroundedPeriodicCircuit spec) (Lblocks : ℕ) (hLb : 3 ≤ Lblocks) (y : Fin Lblocks) :
    let dDbl := spec.d * spec.d
    let D := dDbl ^ circ.b
    let L := circ.b * Lblocks
    let hL : 0 < L := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos) (by omega)
    let hLbPos : 0 < Lblocks := by omega
    let eL : (Fin Lblocks → Fin D) ≃ (Fin L → Fin dDbl) :=
      (blockedConfigEquiv dDbl circ.b Lblocks).trans
        (Equiv.arrowCongr (finCongr (Nat.mul_comm Lblocks circ.b)) (Equiv.refl (Fin dDbl)))
    let edgeSum := embedOnRing hL ⟨(y.val * circ.b) % L, Nat.mod_lt _ hL⟩ (unroundedLocalEdgeSum spec circ)
    let vac : Fin L → Fin dDbl := fun _ => ⟨0, Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)⟩
    Matrix.reindex eL eL (embedOnRing hLbPos y (computedUnroundedEdgeMatrix spec circ)) =
      edgeSum - edgeSum vac vac • (1 : LocalObs dDbl L) := by
  intro dDbl D L hL hLbPos eL edgeSum vac
  have hdDbl : 0 < dDbl := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
  have hD : 0 < D := block_dim_pos spec.hd
  have h3b : 0 < 3 * circ.b := three_mul_b_pos_unrounded circ
  have hb_pos : 0 < circ.b := Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos
  -- Step 1: Identify `rawEdge` in `computedUnroundedEdgeMatrix` with `reindex equiv2b.symm (unroundedLocalEdgeSum)`.
  let equiv2b : (Fin 2 → Fin D) ≃ (Fin (2 * circ.b) → Fin dDbl) := blockedConfigEquiv dDbl circ.b 2
  let S := (circ.layers.map (·.maxGateLen)).sum
  let U3b := unroundedCircuitUnitaryOnRing circ (3 * circ.b) h3b
  let raw3b : LocalObs dDbl (3 * circ.b) :=
    ∑ x : Fin circ.b,
      U3b * embedOnRing h3b ⟨(S + x.val) % (3 * circ.b), Nat.mod_lt _ h3b⟩ (doubledInteraction spec) * U3bᴴ
  have hraw3b_eq : raw3b = embedOnRing h3b ⟨0, h3b⟩ (unroundedLocalEdgeSum spec circ) := by
    dsimp only [raw3b, unroundedLocalEdgeSum]
    rw [embedOnRing_sum_sf]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hpn3 : circ.period ∣ 3 * circ.b := dvd_trans circ.hb_dvd ⟨3, by ring⟩
    have hc := unroundedCircuit_causal_cone_and_seamFree_eq circ (3 * circ.b) h3b ⟨3, by ring⟩ le_rfl 0 x
      (circ.toRingGateLayers (3 * circ.b) h3b hpn3) (by simp [UnroundedPeriodicCircuit.toRingGateLayers])
      (fun ℓ h1 h2 => by simp [UnroundedPeriodicCircuit.toRingGateLayers]; exact List.Perm.refl _)
    rw [circ.toRingGateLayers_unitary_eq (3 * circ.b) h3b hpn3] at hc
    simpa [Nat.zero_mul, Nat.zero_add] using hc
  let padTo3b (σ : Fin 2 → Fin D) : Fin (3 * circ.b) → Fin dDbl :=
    fun k => if hk : k.val < 2 * circ.b then equiv2b σ ⟨k.val, hk⟩ else ⟨0, hdDbl⟩
  let rawEdge : LocalObs D 2 := fun σ τ => raw3b (padTo3b σ) (padTo3b τ)
  have hrawEdge_eq : rawEdge = Matrix.reindex equiv2b.symm equiv2b.symm (unroundedLocalEdgeSum spec circ) := by
    ext σ τ
    change raw3b (padTo3b σ) (padTo3b τ) = unroundedLocalEdgeSum spec circ (equiv2b σ) (equiv2b τ)
    rw [hraw3b_eq]
    unfold embedOnRing
    have hpad_out : ∀ k : Fin (3 * circ.b),
        (∀ j : Fin (2 * circ.b), ringSite (3 * circ.b) h3b ⟨0, h3b⟩ j.val ≠ k) →
        padTo3b σ k = padTo3b τ k := by
      intro k hk
      have hge : ¬ k.val < 2 * circ.b := fun hlt =>
        hk ⟨k.val, hlt⟩ (by apply Fin.ext; simp [ringSite, Nat.mod_eq_of_lt k.isLt])
      simp [padTo3b, hge]
    rw [if_pos hpad_out]
    have harg : ∀ f : Fin 2 → Fin D,
        (fun j : Fin (2 * circ.b) => padTo3b f (ringSite (3 * circ.b) h3b ⟨0, h3b⟩ j.val)) = equiv2b f := by
      intro f; funext j
      have hj : (ringSite (3 * circ.b) h3b ⟨0, h3b⟩ j.val).val = j.val := by
        simp [ringSite, Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt (by omega : 2 * circ.b ≤ 3 * circ.b))]
      have hlt : (ringSite (3 * circ.b) h3b ⟨0, h3b⟩ j.val).val < 2 * circ.b := by rw [hj]; exact j.isLt
      simp only [padTo3b, hlt, ↓reduceDIte]
      exact congrArg (equiv2b f) (Fin.ext hj)
    rw [harg σ, harg τ]
  -- Step 2: Reindex `embedOnRing hLbPos y rawEdge` to `edgeSum`.
  have hreindex_raw : Matrix.reindex eL eL (embedOnRing hLbPos y rawEdge) = edgeSum := by
    have heL_apply : ∀ (σ : Fin Lblocks → Fin D) (k : Fin L),
        eL σ k = (finFunctionFinEquiv (m := dDbl) (n := circ.b)).symm
          (σ ⟨k.val / circ.b, Nat.div_lt_of_lt_mul k.isLt⟩)
          ⟨k.val % circ.b, Nat.mod_lt _ hb_pos⟩ := fun _ _ => rfl
    have he2b_apply : ∀ (σ : Fin 2 → Fin D) (j : Fin (2 * circ.b)),
        equiv2b σ j = (finFunctionFinEquiv (m := dDbl) (n := circ.b)).symm
          (σ ⟨j.val / circ.b, Nat.div_lt_of_lt_mul (by have hj := j.isLt; linarith)⟩)
          ⟨j.val % circ.b, Nat.mod_lt _ hb_pos⟩ := fun _ _ => rfl
    have hblock_idx : ∀ (j : Fin (2 * circ.b)),
        (ringSite L hL ⟨(y.val * circ.b) % L, Nat.mod_lt _ hL⟩ j.val).val / circ.b =
          (ringSite Lblocks hLbPos y (j.val / circ.b)).val ∧
        (ringSite L hL ⟨(y.val * circ.b) % L, Nat.mod_lt _ hL⟩ j.val).val % circ.b =
          j.val % circ.b := by
      intro j
      have hdiv_mod : (y.val * circ.b + j.val) % L =
          ((y.val + j.val / circ.b) % Lblocks) * circ.b + j.val % circ.b := by
        have hj_eq : j.val = (j.val / circ.b) * circ.b + j.val % circ.b := (Nat.div_add_mod' j.val circ.b).symm
        have hsum : y.val * circ.b + j.val = (y.val + j.val / circ.b) * circ.b + j.val % circ.b := by
          calc y.val * circ.b + j.val
              = y.val * circ.b + (j.val / circ.b * circ.b + j.val % circ.b) := by rw [← hj_eq]
            _ = (y.val + j.val / circ.b) * circ.b + j.val % circ.b := by ring
        rw [hsum]
        have hrem : j.val % circ.b < circ.b := Nat.mod_lt _ hb_pos
        have hmul_lt : ((y.val + j.val / circ.b) % Lblocks) * circ.b + j.val % circ.b < L := by
          have h1 : (y.val + j.val / circ.b) % Lblocks + 1 ≤ Lblocks := Nat.mod_lt _ hLbPos
          have h2 : ((y.val + j.val / circ.b) % Lblocks + 1) * circ.b ≤ Lblocks * circ.b :=
            Nat.mul_le_mul_right circ.b h1
          have h3 : Lblocks * circ.b = L := Nat.mul_comm Lblocks circ.b
          nlinarith
        have hmod_div : (y.val + j.val / circ.b) * circ.b =
            ((y.val + j.val / circ.b) / Lblocks) * L + ((y.val + j.val / circ.b) % Lblocks) * circ.b := by
          have h0 := (Nat.div_add_mod' (y.val + j.val / circ.b) Lblocks).symm
          calc (y.val + j.val / circ.b) * circ.b
              = ((y.val + j.val / circ.b) / Lblocks * Lblocks + (y.val + j.val / circ.b) % Lblocks) * circ.b := by rw [← h0]
            _ = (y.val + j.val / circ.b) / Lblocks * (circ.b * Lblocks) + (y.val + j.val / circ.b) % Lblocks * circ.b := by ring
        rw [hmod_div, Nat.add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmul_lt]
      simp only [ringSite, Nat.mod_add_mod, hdiv_mod]
      constructor
      · rw [Nat.mul_comm _ circ.b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hb_pos), Nat.add_zero]
      · rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
    ext σ' τ'
    obtain ⟨σ, rfl⟩ := eL.surjective σ'
    obtain ⟨τ, rfl⟩ := eL.surjective τ'
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      hrawEdge_eq, edgeSum, embedOnRing]
    have hiff :
        (∀ k : Fin Lblocks, (∀ j : Fin 2, ringSite Lblocks hLbPos y j.val ≠ k) → σ k = τ k) ↔
        (∀ k : Fin L, (∀ j : Fin (2 * circ.b),
          ringSite L hL ⟨(y.val * circ.b) % L, Nat.mod_lt _ hL⟩ j.val ≠ k) → eL σ k = eL τ k) := by
      constructor
      · intro hblk k hk
        rw [heL_apply, heL_apply]
        refine congrArg (fun x => (finFunctionFinEquiv (m := dDbl) (n := circ.b)).symm x _) ?_
        apply hblk ⟨k.val / circ.b, Nat.div_lt_of_lt_mul k.isLt⟩
        intro j hj
        let j2 : Fin (2 * circ.b) := ⟨j.val * circ.b + k.val % circ.b, by
          have := j.isLt; have := Nat.mod_lt k.val hb_pos; nlinarith⟩
        apply hk j2
        apply Fin.ext
        have hbi := hblock_idx j2
        have hj2_div : j2.val / circ.b = j.val := by
          dsimp only [j2]; rw [Nat.mul_comm, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt (Nat.mod_lt _ hb_pos), Nat.add_zero]
        have hj2_mod : j2.val % circ.b = k.val % circ.b := by
          dsimp only [j2]; rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
        have hdiv_eq : (ringSite L hL ⟨(y.val * circ.b) % L, Nat.mod_lt _ hL⟩ j2.val).val / circ.b = k.val / circ.b := by
          rw [hbi.1, hj2_div]; exact congrArg Fin.val hj
        have hmod_eq : (ringSite L hL ⟨(y.val * circ.b) % L, Nat.mod_lt _ hL⟩ j2.val).val % circ.b = k.val % circ.b := by
          rw [hbi.2, hj2_mod]
        rw [← Nat.div_add_mod (ringSite L hL ⟨(y.val * circ.b) % L, Nat.mod_lt _ hL⟩ j2.val).val circ.b,
            ← Nat.div_add_mod k.val circ.b, hdiv_eq, hmod_eq]
      · intro hsite blk hblk
        apply (finFunctionFinEquiv (m := dDbl) (n := circ.b)).symm.injective
        funext r
        let k : Fin L := ⟨blk.val * circ.b + r.val, by
          have h1 : blk.val + 1 ≤ Lblocks := blk.isLt
          have h2 : (blk.val + 1) * circ.b ≤ Lblocks * circ.b := Nat.mul_le_mul_right circ.b h1
          have h3 : Lblocks * circ.b = L := Nat.mul_comm Lblocks circ.b
          have := r.isLt; nlinarith⟩
        have hk_div : k.val / circ.b = blk.val := by
          dsimp only [k]; rw [Nat.mul_comm, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
        have hk_mod : k.val % circ.b = r.val := by
          dsimp only [k]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        have hkne : ∀ j : Fin (2 * circ.b), ringSite L hL ⟨(y.val * circ.b) % L, Nat.mod_lt _ hL⟩ j.val ≠ k := by
          intro j hjk
          have hbi := (hblock_idx j).1
          rw [hjk, hk_div] at hbi
          have hj2 : j.val / circ.b < 2 := Nat.div_lt_of_lt_mul (by have := j.isLt; linarith)
          exact hblk ⟨j.val / circ.b, hj2⟩ (Fin.ext hbi.symm)
        have heq := hsite k hkne
        rw [heL_apply, heL_apply] at heq
        have hfin1 : (⟨k.val / circ.b, Nat.div_lt_of_lt_mul k.isLt⟩ : Fin Lblocks) = blk := Fin.ext hk_div
        have hfin2 : (⟨k.val % circ.b, Nat.mod_lt _ hb_pos⟩ : Fin circ.b) = r := Fin.ext hk_mod
        simpa [hfin1, hfin2] using heq
    by_cases h : ∀ k : Fin Lblocks, (∀ j : Fin 2, ringSite Lblocks hLbPos y j.val ≠ k) → σ k = τ k
    · rw [if_pos h, if_pos (hiff.mp h)]
      have harg : ∀ f : Fin Lblocks → Fin D,
          equiv2b (fun j : Fin 2 => f (ringSite Lblocks hLbPos y j.val)) =
          (fun j : Fin (2 * circ.b) => eL f (ringSite L hL ⟨(y.val * circ.b) % L, Nat.mod_lt _ hL⟩ j.val)) := by
        intro f; funext j
        rw [he2b_apply, heL_apply]
        have hbi := hblock_idx j
        exact congr
          (congrArg (fun x => (finFunctionFinEquiv (m := dDbl) (n := circ.b)).symm (f x)) (Fin.ext hbi.1.symm))
          (Fin.ext hbi.2.symm)
      simp only [Equiv.symm_symm, harg]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  -- Step 3: Subtract `e00 • 1` (`e00 = edgeSum vac vac`)!
  have he00 : rawEdge (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) = edgeSum vac vac := by
    have hv_eL : eL (fun _ => ⟨0, hD⟩) = vac := by
      funext k; change (finFunctionFinEquiv (m := dDbl) (n := circ.b)).symm ⟨0, hD⟩ _ = ⟨0, hdDbl⟩
      rw [finFunctionFinEquiv_symm_zero_sf hdDbl]
    have h1 := congrFun (congrFun hreindex_raw vac) vac
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ← hv_eL, Equiv.symm_apply_apply] at h1
    simpa [embedOnRing, hv_eL] using h1
  have hcomp_eq : computedUnroundedEdgeMatrix spec circ =
      rawEdge - rawEdge (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) • (1 : LocalObs D 2) := rfl
  rw [hcomp_eq, embedOnRing_sub_sf, embedOnRing_smul_sf, embedOnRing_one_sf, he00]
  ext σ τ
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, ← hreindex_raw]
  congr 2
  by_cases hst : σ = τ
  · subst hst; simp
  · have hne : eL.symm σ ≠ eL.symm τ := fun h => hst (eL.symm.injective h)
    rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne hst]

/-- **MAIN THEOREM (Exact Seam-Free Window Compression Recovery — TeX 960–986, 100% Pure Mathlib):**
On a doubled ring of `L = circ.b * Lblocks` microscopic sites (`m ≥ 2`, `1 ≤ w0`, `w0 + m + 1 ≤ Lblocks`)
with aligned `m`-block window `W = [w0 * b, (w0 + m) * b)` and vacuum-padding embedding
`J = alignedWindowPad hdDbl w0 hw`:
For ANY finite-depth ring unitary `V = ringCircuitUnitary V_layers` of depth `circ.layers.length`
whose layers agree with `circ.layers` on every gate intersecting the `b`-neighborhood
`[(w0 - 1) * b, (w0 + m + 1) * b)` of `W` (allowing completely arbitrary seam gates outside!),
let `B z := V * embedOnRing hL z (doubledInteraction spec) * Vᴴ` be the `L` truncated ring terms.
Then the `J`-compression of the sum of ALL `L` centered truncated terms equals **EXACTLY**:
```
  (∑ z : Fin L, (B z - B z vac vac • 1)).submatrix J J
    = windowOp hD m hm (computedUnroundedEdgeMatrix spec circ)
```
recovering all `m - 1` interior two-block edges AND both partial edges `leftVacuumCompress`
(`l(a₀)_0`) and `rightVacuumCompress` (`r(a₀)_{m-1}`)! -/
theorem seamFree_window_compression_eq_windowOp {spec : SpinChainSpec}
    (circ : UnroundedPeriodicCircuit spec) (Lblocks m w0 : ℕ)
    (hm : 2 ≤ m) (hw0_lo : 1 ≤ w0) (hw0_hi : w0 + m + 1 ≤ Lblocks)
    (V_layers : List (RingGateLayer (spec.d * spec.d) (circ.b * Lblocks)
      (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos) (by omega))))
    (hlen : V_layers.length = circ.layers.length)
    (hagree : ∀ (ℓ : ℕ) (hℓV : ℓ < V_layers.length) (hℓc : ℓ < circ.layers.length),
      let hL : 0 < circ.b * Lblocks := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos) (by omega)
      (V_layers[ℓ]).AgreesOnRegion
        ((circ.layers[ℓ]).toRingGateLayer hL circ.hPeriod (dvd_trans circ.hb_dvd ⟨Lblocks, rfl⟩))
        (windowNeighborhood circ.b Lblocks m w0 circ.b)) :
    let dDbl := spec.d * spec.d
    let hdDbl : 0 < dDbl := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
    let hD : 0 < dDbl ^ circ.b := block_dim_pos spec.hd
    let L := circ.b * Lblocks
    let hL : 0 < L := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos) (by omega)
    let vac : Fin L → Fin dDbl := fun _ => ⟨0, hdDbl⟩
    let J := alignedWindowPad (dDbl := dDbl) (b := circ.b) (Lblocks := Lblocks) (m := m) hdDbl w0 (by omega)
    let V := ringCircuitUnitary V_layers
    let B : Fin L → LocalObs dDbl L := fun z => V * embedOnRing hL z (doubledInteraction spec) * Vᴴ
    (∑ z : Fin L, (B z - B z vac vac • (1 : LocalObs dDbl L))).submatrix J J =
      windowOp hD m hm (computedUnroundedEdgeMatrix spec circ) := by
  intro dDbl hdDbl hD L hL vac J V B
  have hb_pos : 0 < circ.b := Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos
  have hLbPos : 0 < Lblocks := by omega
  have hLb3 : 3 ≤ Lblocks := by omega
  set S := (circ.layers.map (·.maxGateLen)).sum
  -- Step 1: Reindex `∑ z : Fin L` by `(y, x) : Fin Lblocks × Fin circ.b ↦ (y * b + S + x) % L`!
  let idxOf : Fin Lblocks × Fin circ.b → Fin L := fun p =>
    ⟨(p.1.val * circ.b + S + p.2.val) % L, Nat.mod_lt _ hL⟩
  have hidx_bij : Function.Bijective idxOf := by
    refine (Fintype.bijective_iff_injective_and_card idxOf).mpr ⟨?_, ?_⟩
    · intro p₁ p₂ h
      have hmod : (p₁.1.val * circ.b + S + p₁.2.val) % L = (p₂.1.val * circ.b + S + p₂.2.val) % L :=
        congrArg Fin.val h
      have h1 : (p₁.1.val * circ.b + p₁.2.val) < L := by
        have h1a : (p₁.1.val + 1) * circ.b ≤ Lblocks * circ.b := Nat.mul_le_mul_right circ.b p₁.1.isLt
        have hL_eq : Lblocks * circ.b = L := Nat.mul_comm Lblocks circ.b
        have := p₁.2.isLt; nlinarith
      have h2 : (p₂.1.val * circ.b + p₂.2.val) < L := by
        have h2a : (p₂.1.val + 1) * circ.b ≤ Lblocks * circ.b := Nat.mul_le_mul_right circ.b p₂.1.isLt
        have hL_eq : Lblocks * circ.b = L := Nat.mul_comm Lblocks circ.b
        have := p₂.2.isLt; nlinarith
      have hcancel : (p₁.1.val * circ.b + p₁.2.val) % L = (p₂.1.val * circ.b + p₂.2.val) % L := by
        refine nat_mod_add_cancel_sf (c := S) hL ?_
        have ha : S + (p₁.1.val * circ.b + p₁.2.val) = p₁.1.val * circ.b + S + p₁.2.val := by omega
        have hb' : S + (p₂.1.val * circ.b + p₂.2.val) = p₂.1.val * circ.b + S + p₂.2.val := by omega
        rw [ha, hb']; exact hmod
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hcancel
      have hdiv : p₁.1.val = p₂.1.val := by
        have := congrArg (· / circ.b) hcancel
        rw [Nat.mul_comm _ circ.b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt p₁.2.isLt, Nat.add_zero,
          Nat.mul_comm _ circ.b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt p₂.2.isLt, Nat.add_zero] at this
        exact this
      have hrem : p₁.2.val = p₂.2.val := by
        have := congrArg (· % circ.b) hcancel
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p₁.2.isLt,
          Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p₂.2.isLt] at this
        exact this
      exact Prod.ext (Fin.ext hdiv) (Fin.ext hrem)
    · simp [L, Nat.mul_comm]
  let idxEquiv : Fin Lblocks × Fin circ.b ≃ Fin L := Equiv.ofBijective idxOf hidx_bij
  have hsub_sum :
      (∑ z : Fin L, (B z - B z vac vac • (1 : LocalObs dDbl L))).submatrix J J =
      ∑ p : Fin Lblocks × Fin circ.b,
        (B (idxEquiv p) - B (idxEquiv p) vac vac • (1 : LocalObs dDbl L)).submatrix J J := by
    trans (∑ z : Fin L, (B z - B z vac vac • (1 : LocalObs dDbl L)).submatrix J J)
    · ext σ τ; simp [Matrix.submatrix_apply, Matrix.sum_apply]
    · exact (Equiv.sum_comp idxEquiv _).symm
  rw [hsub_sum, Fintype.sum_prod_type]
  -- Step 2: For each block `y : Fin Lblocks`, evaluate `∑ x : Fin circ.b, (B (idxOf (y, x)) - ...).submatrix J J`!
  let a₀ := computedUnroundedEdgeMatrix spec circ
  let pad := blockWindowPad (Lblocks := Lblocks) (m := m) hD w0 (by omega)
  let eL : (Fin Lblocks → Fin (dDbl ^ circ.b)) ≃ (Fin L → Fin dDbl) :=
    (blockedConfigEquiv dDbl circ.b Lblocks).trans
      (Equiv.arrowCongr (finCongr (Nat.mul_comm Lblocks circ.b)) (Equiv.refl (Fin dDbl)))
  have hoff_zero : ∀ y : Fin Lblocks, (y.val + 1 < w0 ∨ w0 + m ≤ y.val) →
      (∑ x : Fin circ.b, (B (idxEquiv (y, x)) - B (idxEquiv (y, x)) vac vac • 1).submatrix J J) = 0 := by
    intro y hy_off
    refine Finset.sum_eq_zero (fun x _ => ?_)
    obtain ⟨A, hdisj, hsupp⟩ := offWindow_term_supported_disjoint circ Lblocks m w0 hm hw0_lo hw0_hi
      V_layers hlen hagree y hy_off x
    exact centered_submatrix_eq_zero_of_disjoint hdDbl w0 (by omega) A hdisj _ hsupp
  have hactive_eq : ∀ y : Fin Lblocks, (w0 - 1 ≤ y.val ∧ y.val < w0 + m) →
      (∑ x : Fin circ.b, (B (idxEquiv (y, x)) - B (idxEquiv (y, x)) vac vac • 1).submatrix J J) =
        (embedOnRing hLbPos y a₀).submatrix pad pad := by
    intro y hy_act
    have hsub_sum_x :
        (∑ x : Fin circ.b, (B (idxEquiv (y, x)) - B (idxEquiv (y, x)) vac vac • (1 : LocalObs dDbl L))).submatrix J J =
        ∑ x : Fin circ.b, (B (idxEquiv (y, x)) - B (idxEquiv (y, x)) vac vac • (1 : LocalObs dDbl L)).submatrix J J := by
      ext σ τ; simp [Matrix.submatrix_apply, Matrix.sum_apply]
    rw [← hsub_sum_x]
    have hsum_B : ∑ x : Fin circ.b, B (idxEquiv (y, x)) =
        embedOnRing hL ⟨(y.val * circ.b) % L, Nat.mod_lt _ hL⟩ (unroundedLocalEdgeSum spec circ) := by
      unfold unroundedLocalEdgeSum
      rw [embedOnRing_sum_sf]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hsub_reg : intervalArc hL (y.val * circ.b) 0 (2 * circ.b) ⊆
          windowNeighborhood circ.b Lblocks m w0 circ.b := by
        intro z hz
        obtain ⟨j, rfl⟩ := (mem_ringArc_iff hL _ _ z).mp hz
        simp only [windowNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and, ringSite,
          Nat.add_zero, Nat.mod_add_mod]
        have hj := j.isLt
        have hlt : y.val * circ.b + j.val < L := by
          have h1 : (y.val + 2) * circ.b ≤ Lblocks * circ.b := Nat.mul_le_mul_right circ.b (by omega)
          have hL_eq : Lblocks * circ.b = L := Nat.mul_comm Lblocks circ.b
          rw [Nat.add_mul, hL_eq] at h1; omega
        rw [Nat.mod_eq_of_lt hlt]
        have hlo : (w0 - 1) * circ.b ≤ y.val * circ.b := Nat.mul_le_mul_right circ.b hy_act.1
        have hhi : (y.val + 2) * circ.b ≤ (w0 + m + 1) * circ.b := Nat.mul_le_mul_right circ.b (by omega)
        have hsub_eq : (w0 - 1) * circ.b = w0 * circ.b - circ.b := by
          rw [Nat.sub_mul, Nat.one_mul]
        rw [Nat.add_mul] at hhi
        have hhi_rhs : (w0 + m + 1) * circ.b = (w0 + m) * circ.b + circ.b := by
          rw [Nat.add_mul, one_mul]
        constructor <;> omega
      have hagr_y : ∀ (ℓ : ℕ) (hℓV : ℓ < V_layers.length) (hℓc : ℓ < circ.layers.length),
          (V_layers[ℓ]).AgreesOnRegion
            ((circ.layers[ℓ]).toRingGateLayer hL circ.hPeriod (dvd_trans circ.hb_dvd ⟨Lblocks, rfl⟩))
            (intervalArc hL (y.val * circ.b) 0 (2 * circ.b)) := by
        intro ℓ hℓV hℓc
        have hfull := hagree ℓ hℓV hℓc
        unfold RingGateLayer.AgreesOnRegion at hfull ⊢
        have hff : ∀ (Lg : RingGateLayer dDbl L hL),
            Lg.gates.filter (fun g => decide (¬ Disjoint (g.arc hL) (intervalArc hL (y.val * circ.b) 0 (2 * circ.b)))) =
            (Lg.gates.filter (fun g => decide (¬ Disjoint (g.arc hL) (windowNeighborhood circ.b Lblocks m w0 circ.b)))).filter
              (fun g => decide (¬ Disjoint (g.arc hL) (intervalArc hL (y.val * circ.b) 0 (2 * circ.b)))) := by
          intro Lg
          rw [List.filter_filter]
          refine List.filter_congr (fun g _ => ?_)
          by_cases hA : ¬ Disjoint (g.arc hL) (intervalArc hL (y.val * circ.b) 0 (2 * circ.b))
          · have hR : ¬ Disjoint (g.arc hL) (windowNeighborhood circ.b Lblocks m w0 circ.b) :=
              fun hd => hA (Disjoint.mono_right hsub_reg hd)
            simp [hA, hR]
          · simp [hA]
        rw [hff _, hff _]
        exact hfull.filter _
      exact unroundedCircuit_causal_cone_and_seamFree_eq circ L hL ⟨Lblocks, rfl⟩
        (by rw [Nat.mul_comm 3 circ.b]; exact Nat.mul_le_mul_left circ.b hLb3 : 3 * circ.b ≤ L) y.val x V_layers hlen hagr_y
    have hsum_centered : ∑ x : Fin circ.b, (B (idxEquiv (y, x)) - B (idxEquiv (y, x)) vac vac • (1 : LocalObs dDbl L)) =
        embedOnRing hL ⟨(y.val * circ.b) % L, Nat.mod_lt _ hL⟩ (unroundedLocalEdgeSum spec circ) -
        (embedOnRing hL ⟨(y.val * circ.b) % L, Nat.mod_lt _ hL⟩ (unroundedLocalEdgeSum spec circ) vac vac) •
          (1 : LocalObs dDbl L) := by
      rw [Finset.sum_sub_distrib, hsum_B, ← Finset.sum_smul]
      congr 2
      have hv := congrFun (congrFun hsum_B vac) vac
      simpa [Matrix.sum_apply] using hv
    rw [hsum_centered, ← reindex_eL_computedUnroundedEdge circ Lblocks hLb3 y]
    ext σ τ
    simp only [Matrix.submatrix_apply, Matrix.reindex_apply]
    have hJσ : J σ = eL (pad σ) := alignedWindowPad_eq_eL_comp hdDbl circ.hb_pos w0 (by omega) σ
    have hJτ : J τ = eL (pad τ) := alignedWindowPad_eq_eL_comp hdDbl circ.hb_pos w0 (by omega) τ
    rw [hJσ, hJτ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  -- Step 3: Restrict `∑ y : Fin Lblocks` to the `m + 1` active edges `{w0 - 1, w0, ..., w0 + m - 1}`!
  let activeSet : Finset (Fin Lblocks) := Finset.univ.filter (fun y => w0 - 1 ≤ y.val ∧ y.val < w0 + m)
  have hsum_active :
      ∑ y : Fin Lblocks, ∑ x : Fin circ.b, (B (idxEquiv (y, x)) - B (idxEquiv (y, x)) vac vac • 1).submatrix J J =
      ∑ y ∈ activeSet, (embedOnRing hLbPos y a₀).submatrix pad pad := by
    rw [← Finset.sum_subset (Finset.subset_univ activeSet)]
    · refine Finset.sum_congr rfl (fun y hy => hactive_eq y (Finset.mem_filter.mp hy).2)
    · intro y _ hyNot
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hyNot
      exact hoff_zero y (by omega)
  rw [hsum_active]
  -- Split `activeSet` into `{w0 - 1} ∪ {w0 + i | i : Fin (m - 1)} ∪ {w0 + m - 1}`!
  let yL : Fin Lblocks := ⟨w0 - 1, by omega⟩
  let yR : Fin Lblocks := ⟨w0 + m - 1, by omega⟩
  let yInt (i : Fin (m - 1)) : Fin Lblocks := ⟨w0 + i.val, by have := i.isLt; omega⟩
  let intSet : Finset (Fin Lblocks) := Finset.univ.image yInt
  have hact_eq : activeSet = insert yL (insert yR intSet) := by
    ext y
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      intSet, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hL_eq : y.val = w0 - 1
      · exact Or.inl (Fin.ext hL_eq)
      · by_cases hR_eq : y.val = w0 + m - 1
        · exact Or.inr (Or.inl (Fin.ext hR_eq))
        · exact Or.inr (Or.inr ⟨⟨y.val - w0, by omega⟩, Fin.ext (by dsimp [yInt]; omega)⟩)
    · rintro (rfl | rfl | ⟨i, rfl⟩)
      · dsimp [yL]; omega
      · dsimp [yR]; omega
      · dsimp [yInt]; have := i.isLt; omega
  have hyL_ne_yR : yL ≠ yR := by intro h; have := congrArg Fin.val h; dsimp [yL, yR] at this; omega
  have hyL_not_int : yL ∉ intSet := by
    simp only [intSet, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, hi⟩; have := congrArg Fin.val hi; dsimp [yInt, yL] at this; omega
  have hyR_not_int : yR ∉ intSet := by
    simp only [intSet, Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, hi⟩; have := congrArg Fin.val hi; dsimp [yInt, yR] at this; have := i.isLt; omega
  have hyInt_inj : Function.Injective yInt := by
    intro i₁ i₂ h; have := congrArg Fin.val h; dsimp [yInt] at this; exact Fin.ext (by omega)
  rw [hact_eq, Finset.sum_insert (by simp [hyL_ne_yR, hyL_not_int]),
    Finset.sum_insert hyR_not_int, Finset.sum_image (fun _ _ _ _ h => hyInt_inj h)]
  have hL_term := blockWindowPad_leftEdge hD hm w0 hw0_lo hw0_hi a₀
  have hR_term := blockWindowPad_rightEdge hD hm w0 hw0_hi a₀
  have hInt_term : ∀ i : Fin (m - 1),
      (embedOnRing hLbPos (yInt i) a₀).submatrix pad pad = embedSubinterval i.val (window_edge_bound i) a₀ :=
    fun i => blockWindowPad_interiorEdge hD w0 hw0_hi i a₀
  rw [hL_term, hR_term]
  have hsum_int : ∑ i : Fin (m - 1), (embedOnRing hLbPos (yInt i) a₀).submatrix pad pad =
      ∑ i : Fin (m - 1), embedSubinterval i.val (window_edge_bound i) a₀ :=
    Finset.sum_congr rfl (fun i _ => hInt_term i)
  rw [hsum_int]
  unfold windowOp
  abel

/-- **Corollary (`seamFree_window_compression_4m10`):**
Specialization of `seamFree_window_compression_eq_windowOp` to the TeX 960–986 ring size
`L = circ.b * (4 * m + 10)` (`m ≥ 2`), with any aligned window offset `w0` satisfying
`1 ≤ w0` and `w0 + m + 1 ≤ 4 * m + 10` (e.g. placed at distance `> 2 * S + 2 * r` from any
exceptional seam `E_s`). -/
theorem seamFree_window_compression_4m10 {spec : SpinChainSpec}
    (circ : UnroundedPeriodicCircuit spec) (m w0 : ℕ)
    (hm : 2 ≤ m) (hw0_lo : 1 ≤ w0) (hw0_hi : w0 + m + 1 ≤ 4 * m + 10)
    (V_layers : List (RingGateLayer (spec.d * spec.d) (circ.b * (4 * m + 10))
      (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos) (by omega))))
    (hlen : V_layers.length = circ.layers.length)
    (hagree : ∀ (ℓ : ℕ) (hℓV : ℓ < V_layers.length) (hℓc : ℓ < circ.layers.length),
      let hL : 0 < circ.b * (4 * m + 10) := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos) (by omega)
      (V_layers[ℓ]).AgreesOnRegion
        ((circ.layers[ℓ]).toRingGateLayer hL circ.hPeriod (dvd_trans circ.hb_dvd ⟨4 * m + 10, rfl⟩))
        (windowNeighborhood circ.b (4 * m + 10) m w0 circ.b)) :
    let dDbl := spec.d * spec.d
    let hdDbl : 0 < dDbl := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
    let hD : 0 < dDbl ^ circ.b := block_dim_pos spec.hd
    let L := circ.b * (4 * m + 10)
    let hL : 0 < L := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos) (by omega)
    let vac : Fin L → Fin dDbl := fun _ => ⟨0, hdDbl⟩
    let J := alignedWindowPad (dDbl := dDbl) (b := circ.b) (Lblocks := 4 * m + 10) (m := m) hdDbl w0 (by omega)
    let V := ringCircuitUnitary V_layers
    let B : Fin L → LocalObs dDbl L := fun z => V * embedOnRing hL z (doubledInteraction spec) * Vᴴ
    (∑ z : Fin L, (B z - B z vac vac • (1 : LocalObs dDbl L))).submatrix J J =
      windowOp hD m hm (computedUnroundedEdgeMatrix spec circ) :=
  seamFree_window_compression_eq_windowOp circ (4 * m + 10) m w0 hm hw0_lo hw0_hi V_layers hlen hagree

/-- **Corollary (`periodic_window_compression_eq_windowOp`):**
For the pure periodic circuit unitary `U = unroundedCircuitUnitaryOnRing circ L hL` on
`L = circ.b * Lblocks` sites (`m ≥ 2`, `1 ≤ w0`, `w0 + m + 1 ≤ Lblocks`), the `alignedWindowPad`
compression of the sum of all `L` centered conjugated terms equals **EXACTLY**
`windowOp hD m hm (computedUnroundedEdgeMatrix spec circ)`. -/
theorem periodic_window_compression_eq_windowOp {spec : SpinChainSpec}
    (circ : UnroundedPeriodicCircuit spec) (Lblocks m w0 : ℕ)
    (hm : 2 ≤ m) (hw0_lo : 1 ≤ w0) (hw0_hi : w0 + m + 1 ≤ Lblocks) :
    let dDbl := spec.d * spec.d
    let hdDbl : 0 < dDbl := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
    let hD : 0 < dDbl ^ circ.b := block_dim_pos spec.hd
    let L := circ.b * Lblocks
    let hL : 0 < L := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos) (by omega)
    let vac : Fin L → Fin dDbl := fun _ => ⟨0, hdDbl⟩
    let J := alignedWindowPad (dDbl := dDbl) (b := circ.b) (Lblocks := Lblocks) (m := m) hdDbl w0 (by omega)
    let U := unroundedCircuitUnitaryOnRing circ L hL
    let B : Fin L → LocalObs dDbl L := fun z => U * embedOnRing hL z (doubledInteraction spec) * Uᴴ
    (∑ z : Fin L, (B z - B z vac vac • (1 : LocalObs dDbl L))).submatrix J J =
      windowOp hD m hm (computedUnroundedEdgeMatrix spec circ) := by
  intro dDbl hdDbl hD L hL vac J U B
  have hpn : circ.period ∣ L := dvd_trans circ.hb_dvd ⟨Lblocks, rfl⟩
  have hU_eq : U = ringCircuitUnitary (circ.toRingGateLayers L hL hpn) :=
    (circ.toRingGateLayers_unitary_eq L hL hpn).symm
  have hmain := seamFree_window_compression_eq_windowOp circ Lblocks m w0 hm hw0_lo hw0_hi
    (circ.toRingGateLayers L hL hpn) (by simp [UnroundedPeriodicCircuit.toRingGateLayers])
    (fun ℓ h1 h2 => by simp [UnroundedPeriodicCircuit.toRingGateLayers]; exact List.Perm.refl _)
  simpa [B, hU_eq] using hmain

end UniqueGroundState1DSpectralGap
