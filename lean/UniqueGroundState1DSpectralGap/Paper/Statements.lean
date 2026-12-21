-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.SpinChain
public import UniqueGroundState1DSpectralGap.Defs.CertificatesAndAlgorithms
public import UniqueGroundState1DSpectralGap.Defs.CitedInputs
public import UniqueGroundState1DSpectralGap.Defs.ExternalInputs
import UniqueGroundState1DSpectralGap.Proofs.Sec1_Main
import UniqueGroundState1DSpectralGap.Proofs.Sec2_Line
import UniqueGroundState1DSpectralGap.Proofs.Sec3_Sew
import UniqueGroundState1DSpectralGap.Proofs.Sec4_Relative
import UniqueGroundState1DSpectralGap.Proofs.Sec5_CircuitGap
import UniqueGroundState1DSpectralGap.Proofs.Sec5_Window
import UniqueGroundState1DSpectralGap.Proofs.Sec6_Comp
import UniqueGroundState1DSpectralGap.Proofs.Sec7_Rate
import UniqueGroundState1DSpectralGap.Proofs.Sec8_Heisenberg
import UniqueGroundState1DSpectralGap.Proofs.NonVacuity
import UniqueGroundState1DSpectralGap.Proofs.App1_Background
import UniqueGroundState1DSpectralGap.Proofs.App2_RCFRealization

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Main paper statements (Sections 1–8)

Every theorem below is stated directly on concrete `SpinChainSpec` objects, concrete
finite-volume twisted ring Hamiltonians `ringHamiltonian` / `ringGap`, concrete
infinite-line ground states `IsGroundState` / `HasUniqueGroundState`, purely finite
algebraic Section 5 certificates `WindowCertificate`, and the SINGLE computable finite-query
uniform suite `buildUniformAlgorithms enc rcf` fixed before quantifying over `spec` and `name`. -/

/-- **Theorem 1.1 (Equivalence of (1)–(4)).**
For any translation-invariant finite-range 1D quantum spin chain `spec`, the following
four conditions are equivalent (with no computability hypothesis):
(1) unique ground state on the infinite line with strictly positive bulk gap `γ > 0`;
(2) uniform positive gap lower bound on all sufficiently large untwisted rings;
(3) uniform positive gap lower bound on all sufficiently large untwisted rings of length
    divisible by some fixed integer `b ≥ 1`;
(4) existence of a purely finite Section 5 lower certificate at some positive rational `h > 0`. -/
theorem thm_1_1_equivalence (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec) :
    let cond1 : Prop :=
      ∃ ω : InfiniteLineState spec.d,
        IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω
    let cond2 : Prop :=
      ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
        δ ≤ ringUntwistedGap spec n hn
    let cond3 : Prop :=
      ∃ b : ℕ, 1 ≤ b ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n →
        δ ≤ ringUntwistedGap spec (b * n) hn
    let cond4 : Prop :=
      ∃ h : ℚ, 0 < h ∧ HasFiniteCertificate spec h
    (cond1 ↔ cond2) ∧ (cond2 ↔ cond3) ∧ (cond3 ↔ cond4) :=
  thm_1_1_equivalence_of
    (fun s b h hc => prop_5_1_certificate_soundness_proof s
      (prop_2_1_periodic_to_uniqueness_proof s b.liZou)
      thm_4_1_effective_perturbation_stability_proof
      (thm_5_0_circuit_ring_gap_proof s) h hc)
    (fun s b ω hω huniq h hh hgap => thm_5_2_certificate_completeness_proof s b
      (fun ω' hω' hu' hp' => (thm_3_1_twisted_ring_convergence_pos_proof s b.ukai b.reconnection ω' hω' hu' hp').1)
      ω hω huniq h hh hgap)
    spec bg

/-- **Theorem 1.1 (Threshold certificate equivalence).**
For every positive rational `h > 0`, a purely finite Section 5 certificate at `h` exists if and
only if the infinite line has a unique ground state `ω` and its bulk spectral gap satisfies `γ(ω) > h`. -/
theorem thm_1_1_certificate_iff (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec)
    (h : ℚ) (hh : 0 < h) :
    HasFiniteCertificate spec h ↔
      ∃ ω : InfiniteLineState spec.d,
        IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω :=
  thm_1_1_certificate_iff_of
    (fun s b h' hc => prop_5_1_certificate_soundness_proof s
      (prop_2_1_periodic_to_uniqueness_proof s b.liZou)
      thm_4_1_effective_perturbation_stability_proof
      (thm_5_0_circuit_ring_gap_proof s) h' hc)
    (fun s b ω hω huniq h' hh' hgap => thm_5_2_certificate_completeness_proof s b
      (fun ω' hω' hu' hp' => (thm_3_1_twisted_ring_convergence_pos_proof s b.ukai b.reconnection ω' hω' hu' hp').1)
      ω hω huniq h' hh' hgap)
    spec bg h hh

/-- **Theorem 1.1 & Section 6 (Uniform semidecidability without promises and running lower bound).**
Using the SINGLE computable finite-query procedure `alg := buildUniformAlgorithms enc rcf`
fixed before quantifying over `spec` and `name`:
(a) `alg.existsCertStep` halts affirmatively iff `spec` has a unique gapped ground state (no promise);
(b) `alg.runningLower` is nondecreasing, converges to `γ(ω)` under uniqueness (including `γ = 0`),
    and stays `0` at every stage whenever competing ground states exist. -/
theorem thm_1_1_semidecidable (enc : RCFEncoders) (rcf : RCFDecider)
    (real : UniformRCFRealization enc rcf) :
    let alg := buildUniformAlgorithms enc rcf
    ∀ (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec)
      (name : EntryName spec.d spec.r),
      NamesInteraction spec name →
      (((∃ t : ℕ, alg.existsCertStep spec.d spec.r name t = true) ↔
        ∃ ω : InfiniteLineState spec.d,
          IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω) ∧
      (∀ t₁ t₂ : ℕ, t₁ ≤ t₂ →
        alg.runningLower spec.d spec.r name t₁ ≤ alg.runningLower spec.d spec.r name t₂) ∧
      (∀ ω : InfiniteLineState spec.d,
        IsGroundState spec ω → HasUniqueGroundState spec →
          Tendsto (fun t => (alg.runningLower spec.d spec.r name t : ℝ))
            atTop (nhds (bulkGap spec ω))) ∧
      (¬ HasUniqueGroundState spec →
        ∀ t : ℕ, alg.runningLower spec.d spec.r name t = 0)) :=
  thm_1_1_semidecidable_of thm_1_1_certificate_iff enc rcf real

/-- **Theorem 1.1 & Section 6 (Uniform computability of the bulk gap under uniqueness).**
Using the SINGLE computable finite-query procedure `alg := buildUniformAlgorithms enc rcf`
fixed before quantifying over `spec` and `name`: given ONLY uniqueness (no positive-gap promise
and no description of the ground state; includes `γ = 0`), for every rational `δ > 0`,
`alg.computeGapStep` halts and outputs a rational `q` within `δ` of `γ(ω)`. -/
theorem thm_1_1_gap_computable (enc : RCFEncoders) (rcf : RCFDecider)
    (real : UniformRCFRealization enc rcf) :
    let alg := buildUniformAlgorithms enc rcf
    ∀ (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec)
      (name : EntryName spec.d spec.r),
      NamesInteraction spec name →
      ∀ (ω : InfiniteLineState spec.d),
        IsGroundState spec ω → HasUniqueGroundState spec →
        ∀ (δ : ℚ), 0 < δ →
          (∃ t : ℕ, ∃ q : ℚ, alg.computeGapStep spec.d spec.r name δ t = some q) ∧
          (∀ t : ℕ, ∀ q : ℚ, alg.computeGapStep spec.d spec.r name δ t = some q →
            |(q : ℝ) - bulkGap spec ω| < (δ : ℝ)) :=
  thm_1_1_gap_computable_of thm_1_1_certificate_iff enc rcf real

/-- **Section 6 (Uniform promised zero-vs-gapped decision under uniqueness).**
Using the SINGLE computable finite-query procedure `alg := buildUniformAlgorithms enc rcf`:
given uniqueness, a positive rational threshold `h > 0`, and the promise `γ(ω) = 0 ∨ γ(ω) ≥ h`,
`alg.promiseDecideStep` halts and decides which case holds (`false ↔ γ = 0`, `true ↔ γ ≥ h`). -/
theorem sec_6_promise_decision (enc : RCFEncoders) (rcf : RCFDecider)
    (real : UniformRCFRealization enc rcf) :
    let alg := buildUniformAlgorithms enc rcf
    ∀ (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec)
      (name : EntryName spec.d spec.r),
      NamesInteraction spec name →
      ∀ (ω : InfiniteLineState spec.d),
        IsGroundState spec ω → HasUniqueGroundState spec →
        ∀ (h : ℚ), 0 < h →
          (bulkGap spec ω = 0 ∨ (h : ℝ) ≤ bulkGap spec ω) →
          (∃ t : ℕ, ∃ b : Bool, alg.promiseDecideStep spec.d spec.r name h t = some b) ∧
          (∀ t : ℕ, ∀ b : Bool, alg.promiseDecideStep spec.d spec.r name h t = some b →
            (b = false ↔ bulkGap spec ω = 0) ∧ (b = true ↔ (h : ℝ) ≤ bulkGap spec ω)) :=
  sec_6_promise_decision_of thm_1_1_certificate_iff enc rcf real

/-- **Proposition 2.1 (From periodic simplicity to unrestricted uniqueness).**
If untwisted rings of every sufficiently large length divisible by a fixed integer `b ≥ 1`
have first spacing at least `δ > 0`, then the infinite line has exactly one ground state
(with no translation-invariance restriction on competitors) and its bulk gap is at least `δ`. -/
theorem prop_2_1_periodic_to_uniqueness (spec : SpinChainSpec)
    (liZou : LiZouDisentanglingInput spec)
    (b : ℕ) (hb : 1 ≤ b) (δ : ℝ) (hδ : 0 < δ)
    (hper : ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n → δ ≤ ringUntwistedGap spec (b * n) hn) :
    ∃ ω : InfiniteLineState spec.d,
      IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ δ ≤ bulkGap spec ω :=
  prop_2_1_periodic_to_uniqueness_proof spec liZou b hb δ hδ hper

/-- **Theorem 3.1 (Positive-gap case: uniform twisted-ring and spectral convergence).**
Suppose the infinite line has a unique ground state `ω` with `γ = bulkGap spec ω > 0`.
Using the Section 3 direct split argument from Ukai (arXiv:2407.12324v1, Theorem 3.1):
(a) the twisted ring first spacings `γ_{n,g}` converge to `γ` uniformly over all on-site
    symmetry twists `g` (in particular the ground level is eventually simple, including on
    odd ring lengths);
(b) the distance functions `x ↦ dist(x, spec(H_{n,g} - E_{n,g}))` converge uniformly on every
    compact interval `[0, R]` to `x ↦ dist(x, spec K)`, uniformly in `g`. -/
theorem thm_3_1_twisted_ring_convergence_pos (spec : SpinChainSpec)
    (ukai : UkaiFactorizationInput spec) (recon : ReconnectionBridgeInput spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hpos : 0 < bulkGap spec ω) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < ε) ∧
    (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ g : OnSiteSymmetry spec,
      0 < ringGap spec (2 * k + 1) (Nat.succ_le_succ (Nat.zero_le (2 * k))) g) ∧
    (∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, ∀ x ∈ Set.Icc (0 : ℝ) R,
        |Metric.infDist x (ringShiftedSpectrum spec n hn g) -
          Metric.infDist x (gnsSpectrum spec ω)| < ε) :=
  thm_3_1_twisted_ring_convergence_pos_proof spec ukai recon ω hω huniq hpos

/-- **Theorem 3.1 (Zero-gap case: uniform convergence of twisted ring spacings to zero).**
UNCONDITIONAL (zero external inputs): if the infinite line has a unique ground state `ω` with
`bulkGap spec ω = 0`, then the twisted ring first spacings `γ_{n,g}` converge to `0` uniformly
over all on-site symmetry twists `g` (proved purely via finite Eq. (14) diagonal compactness). -/
theorem thm_3_1_twisted_ring_convergence_zero (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hzero : bulkGap spec ω = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g| < ε :=
  thm_3_1_twisted_ring_convergence_zero_proof spec ω hω huniq hzero

/-- **Theorem 4.1 (Effective dimension-independent perturbation bound in the product frame).**
On any ring of `L ≥ 3` arbitrary finite-dimensional sites with nearest-neighbor Hermitian terms
`‖G_x‖ ≤ M`, `‖V_x‖ ≤ ε` up to additive scalar shifts, product vacuum `Ω`, `G Ω = 0`,
`G ≥ k N`, `G ≥ g(1 - P)`, and `0 < h < g`: if `ε C(M, h) < min(1, k(1 - h/g))` where
`C(M, h) = 10^19 (1 + 24/h) (1 + 1152(M+1)/h)^8`, then for every `0 ≤ s ≤ 1` the ground
state of `G + s V` is simple and the spectral gap is at least `g (1 - s ε C(M, h) / k) > h`. -/
theorem thm_4_1_effective_perturbation_stability (P : ProductFrameRing)
    (hB : P.SatisfiesBounds) (h : ℝ) (hh : 0 < h) (hhg : h < P.g)
    (hsmall : P.ε * flowConstC P.M h < min 1 (P.k * (1 - h / P.g))) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      h < P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ∧
      P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ≤ P.gap s ∧
      0 < P.gap s :=
  thm_4_1_effective_perturbation_stability_proof P hB h hh hhg hsmall

/-- **Section 5 (Unconditional finite periodic circuit conjugation & doubling spacing equality).**
For any `spec : SpinChainSpec`, any purely finite `circ : PeriodicCircuit spec`, and any ring
of `L ≥ 3` blocks: `blockRingSum hL (computedEdgeMatrix spec circ)` is Hermitian and its first
spacing (counted with multiplicity) equals `ringUntwistedGap spec (circ.b * L)`. -/
theorem thm_5_0_circuit_ring_gap (spec : SpinChainSpec) (circ : PeriodicCircuit spec)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ (hH : (blockRingSum hL (computedEdgeMatrix spec circ)).IsHermitian),
      blockRingGap (block_dim_ge_two spec.hd circ.hb_pos) hL hH =
        ringUntwistedGap spec (circ.b * L)
          (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos)
            (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL)) :=
  thm_5_0_circuit_ring_gap_proof spec circ L hL

/-- **Proposition 5.1 (Soundness of the purely finite lower certificate).**
An accepting Section 5 certificate at positive rational `h` implies unrestricted ground-state
uniqueness on the infinite line and bulk spectral gap strictly greater than `h`. -/
theorem prop_5_1_certificate_soundness (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec)
    (h : ℚ) (hcert : HasFiniteCertificate spec h) :
    ∃ ω : InfiniteLineState spec.d,
      IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω :=
  prop_5_1_certificate_soundness_proof spec
    (prop_2_1_periodic_to_uniqueness_proof spec bg.liZou)
    thm_4_1_effective_perturbation_stability_proof
    (thm_5_0_circuit_ring_gap_proof spec) h hcert

/-- **Theorem 5.2 (Completeness of the purely finite lower certificate).**
If the infinite line has a unique ground state `ω` with positive bulk gap `γ(ω) > 0`, then for
every rational `0 < h < γ(ω)` there exists an accepting purely finite Section 5 certificate at `h`. -/
theorem thm_5_2_certificate_completeness (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec)
    (h : ℚ) (hh : 0 < h) (hgap : (h : ℝ) < bulkGap spec ω) :
    HasFiniteCertificate spec h :=
  thm_5_2_certificate_completeness_proof spec bg
    (fun ω' hω' hu' hp' => (thm_3_1_twisted_ring_convergence_pos_proof spec bg.ukai bg.reconnection ω' hω' hu' hp').1)
    ω hω huniq h hh hgap

/-- **Theorem 7.1 (Uniform effective size threshold, uniform in all on-site symmetry twists).**
Using the SINGLE computable finite-query frozen-bracket procedure `alg := buildUniformAlgorithms enc rcf`
fixed before quantifying over `spec` and `name`: assuming only uniqueness on the line (no
description of the symmetry group and no positive-gap promise), for any rational `δ > 0`,
`alg.computeThresholdStep` halts and outputs `n₀ : ℕ` such that `|γ_{n,g} - γ(ω)| < δ` for
all `n ≥ n₀` and every on-site symmetry twist `g`. -/
theorem thm_7_1_effective_size_threshold (enc : RCFEncoders) (rcf : RCFDecider)
    (real : UniformRCFRealization enc rcf) :
    let alg := buildUniformAlgorithms enc rcf
    ∀ (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec)
      (name : EntryName spec.d spec.r),
      NamesInteraction spec name →
      ∀ (ω : InfiniteLineState spec.d),
        IsGroundState spec ω → HasUniqueGroundState spec →
        ∀ (δ : ℚ), 0 < δ →
          (∃ t : ℕ, ∃ n₀ : ℕ, alg.computeThresholdStep spec.d spec.r name δ t = some n₀) ∧
          (∀ t : ℕ, ∀ n₀ : ℕ, alg.computeThresholdStep spec.d spec.r name δ t = some n₀ →
            ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spec,
              |ringGap spec n hn g - bulkGap spec ω| < (δ : ℝ)) :=
  thm_7_1_effective_size_threshold_of thm_1_1_certificate_iff enc rcf real

/-- **Section 8 (Application to the spin-one Heisenberg antiferromagnet).**
For the concrete `spinOneHeisenberg` chain (`d = 3`, `r = 2`, `p = ∑ S^a ⊗ S^a` in the standard
weight basis `{|1⟩, |0⟩, |-1⟩}`):
(a) Unconditionally (without algorithmic inputs): `∑_a (S^a)^2 = 2 I_3`, `spinOneHeisenbergName`
    is a valid exact-integer entry name, every spin-1 rotation `U` (`IsSpinOneRotation U`)
    preserves `spinOneHeisenberg.p` (giving an `OnSiteSymmetry spinOneHeisenberg`), and
    `0 < (log 20) / 784`;
(b) Given OpenAI Theorem 1.1 and background inputs: unrestricted unique infinite-line ground
    state `ω` (with no translation-invariance restriction on competitors, strengthening Tasaki),
    with `γ(ω) ≥ (log 20) / 784`, uniform convergence `γ_{n,g} → γ(ω)` over all spin rotations
    (including eventual simplicity on odd rings), and uniform computability of both `γ(ω)` and
    the twist-uniform threshold `n₀(δ)` via the single procedure `buildUniformAlgorithms enc rcf`
    applied to `spinOneHeisenbergName`. -/
theorem thm_8_1_spin_one_heisenberg
    (oai : OpenAISpinOneEvenRingInput)
    (bg : ChainBackgroundInputs spinOneHeisenberg)
    (enc : RCFEncoders) (rcf : RCFDecider)
    (real : UniformRCFRealization enc rcf) :
    (spinOneSx * spinOneSx + spinOneSy * spinOneSy + spinOneSz * spinOneSz = (2 : ℂ) • 1) ∧
    NamesInteraction spinOneHeisenberg spinOneHeisenbergName ∧
    (∀ U : Matrix (Fin 3) (Fin 3) ℂ, IsSpinOneRotation U →
      ∃ g : OnSiteSymmetry spinOneHeisenberg, g.U = U) ∧
    0 < Real.log 20 / 784 ∧
    ∃ ω : InfiniteLineState 3,
      IsGroundState spinOneHeisenberg ω ∧
      HasUniqueGroundState spinOneHeisenberg ∧
      Real.log 20 / 784 ≤ bulkGap spinOneHeisenberg ω ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
        ∀ g : OnSiteSymmetry spinOneHeisenberg,
          |ringGap spinOneHeisenberg n hn g - bulkGap spinOneHeisenberg ω| < ε) ∧
      (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ g : OnSiteSymmetry spinOneHeisenberg,
        0 < ringGap spinOneHeisenberg (2 * k + 1)
          (Nat.succ_le_succ (Nat.zero_le (2 * k))) g) ∧
      (let alg := buildUniformAlgorithms enc rcf
       ∀ δ : ℚ, 0 < δ →
        (∃ t : ℕ, ∃ q : ℚ, alg.computeGapStep 3 2 spinOneHeisenbergName δ t = some q) ∧
        (∀ t : ℕ, ∀ q : ℚ, alg.computeGapStep 3 2 spinOneHeisenbergName δ t = some q →
          |(q : ℝ) - bulkGap spinOneHeisenberg ω| < (δ : ℝ)) ∧
        (∃ t : ℕ, ∃ n₀ : ℕ, alg.computeThresholdStep 3 2 spinOneHeisenbergName δ t = some n₀) ∧
        (∀ t : ℕ, ∀ n₀ : ℕ, alg.computeThresholdStep 3 2 spinOneHeisenbergName δ t = some n₀ →
          ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spinOneHeisenberg,
            |ringGap spinOneHeisenberg n hn g - bulkGap spinOneHeisenberg ω| < (δ : ℝ))) :=
  thm_8_1_spin_one_heisenberg_of
    prop_2_1_periodic_to_uniqueness
    (fun s u r ω hω hu hp =>
      let h := thm_3_1_twisted_ring_convergence_pos s u r ω hω hu hp
      ⟨h.1, h.2.1⟩)
    thm_1_1_gap_computable
    thm_7_1_effective_size_threshold
    oai bg enc rcf real

/-- **Section 1 (Uniqueness contrast with Xu et al. and concrete non-vacuity models).**
(a) Under uniqueness, `bulkGap spec ω` coincides with the Xu et al. supremum gap `xuSupGap spec`.
(b) For the concrete classical ferromagnetic Ising chain (`d = 2`, `r = 2`,
    `p = 1 - |00⟩⟨00| - |11⟩⟨11|`), every untwisted ring of length `n ≥ 2` has zero first spacing
    `γ_n = 0`, and there exist TWO DISTINCT infinite-line ground states `ω₀ ≠ ω₁`, EACH with
    strictly positive local excitation gap (`2 ≤ bulkGap classicalIsingFerromagnet ω₀` and
    `2 ≤ bulkGap classicalIsingFerromagnet ω₁`), proving `¬ HasUniqueGroundState classicalIsingFerromagnet`.
(c) Concrete non-vacuity tied to `trivialGappedChain` (`d = 2`, `r = 1`, `p = 1 - |0⟩⟨0|`):
    `ringGap trivialGappedChain n hn g = 1` for every `n ≥ 1` and every symmetry `g`, AND
    there is an explicit `ProductFrameRing` `P` on `L = 3` qubit sites (`D = fun _ => 2`)
    satisfying `P.SatisfiesBounds` with `P.k = 1`, `P.g = 1`, and matching the 3-site untwisted
    ring spacing `P.gap 0 = ringUntwistedGap trivialGappedChain 3 _`. -/
theorem sec_1_xu_contrast_and_nonvacuity :
    (∀ (spec : SpinChainSpec) (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec →
        xuSupGap spec = bulkGap spec ω) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      ringUntwistedGap classicalIsingFerromagnet n (Nat.le_trans (Nat.le_succ 1) hn) = 0) ∧
    (∃ ω₀ ω₁ : InfiniteLineState 2,
      ω₀ ≠ ω₁ ∧
      IsGroundState classicalIsingFerromagnet ω₀ ∧
      IsGroundState classicalIsingFerromagnet ω₁ ∧
      2 ≤ bulkGap classicalIsingFerromagnet ω₀ ∧
      2 ≤ bulkGap classicalIsingFerromagnet ω₁) ∧
    (¬ HasUniqueGroundState classicalIsingFerromagnet) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry trivialGappedChain),
      ringGap trivialGappedChain n hn g = 1) ∧
    (∃ P : ProductFrameRing,
      P.L = 3 ∧
      (∀ x, P.D x = 2) ∧
      P.SatisfiesBounds ∧
      P.k = 1 ∧ P.g = 1 ∧
      P.gap 0 = ringUntwistedGap trivialGappedChain 3 (Nat.succ_le_succ (Nat.zero_le 2))) :=
  sec_1_xu_contrast_and_nonvacuity_proof

/-- **Application Target 1 (Infinite-volume background bundle from cited external results).**
For every translation-invariant finite-range spin chain `spec : SpinChainSpec`, given the
narrowed source-cited external physics and operator-algebraic inputs `hExt : ExternalPhysicsInputs spec`
(Li–Zou `arXiv:2611.06528v1`, Ukai `arXiv:2407.12324v1` Thm. 3.1, Watrous QIT Ch. 5, Matsui
`arXiv:1109.5778v1` Cor. 1.6, Nachtergaele–Sims, Pillet §4.8, Stone/FAU `rep14`, Spiegel et al.),
the full infinite-volume background bundle `ChainBackgroundInputs spec` is inhabited. -/
theorem app_1_chain_background_inputs (spec : SpinChainSpec)
    (hExt : ExternalPhysicsInputs spec) :
    Nonempty (ChainBackgroundInputs spec) :=
  app_1_chain_background_inputs_proof spec hExt

/-- **Application Target 2 (Effective uniform RCF realization from a computable RCF decider).**
For any genuinely Turing-computable real-closed-field decider `rcf` (`IsComputableRCFDecider rcf`),
given the narrowed Section 7 constructive finite-volume Matsui/GNS inputs `hSec7`, there exists
a single genuinely Turing-computable encoder suite `enc` (`IsComputableRCFEncoders enc`, proved
100% unconditionally) such that `buildUniformAlgorithms enc rcf` satisfies `UniformRCFRealization enc rcf`
across all spin chains `spec` and all valid certified rational entry names `name`. -/
theorem app_2_effective_uniform_rcf_realization (rcf : RCFDecider)
    (hcomp : IsComputableRCFDecider rcf)
    (hSec7 : ∀ spec : SpinChainSpec, Sec7ExternalInputs spec) :
    ∃ enc : RCFEncoders,
      IsComputableRCFEncoders enc ∧ UniformRCFRealization enc rcf :=
  app_2_effective_uniform_rcf_realization_proof rcf hcomp hSec7

end UniqueGroundState1DSpectralGap
