module

public import RequestProject.Jorgenson.ForwardJorgensonM0v2Torus

/-!
# Milestone M0, revised (v2): the conditional Theorem 3.13 after the M0 consistency review

Implements the fixes of `docs/Jorgenson/M0_REVIEW.md` for `ForwardJorgensonM0` /
`ForwardJorgensonM0P1`. New file; the old statements are untouched.

## Statement

`jorgenson_theorem_3_13_M0v2`: for every `GeometricSurface` `X` in `M0ClassV2`, i.e.
* admissible (`Admissible`) of genus ≥ 2, or
* admissible of genus 1 and a genus-one model (`GenusOneModel`: a Tate model *on targets*
  `TateModelOnTargets`, or a marked flat torus `FlatTorusModel`), or
* `p1Surface` (P¹, round metric, O(−1)),

  `X.J = (1 − thetaGenus X) · a(0)`,  `a(0) = jorgensonA0 ζ'(−1)`.

`jorgenson_theorem_3_13_M0v2'` is the same with C4 replaced by the gate input (`GluingGate`).

## What changed w.r.t. M0 (review items)

1. **No `P1Normalization`.** (It is refuted, `not_P1Normalization`.) The P¹ step is proved: J of
   every `P1ModelOnTargets` is J(P¹) (`P1ModelOnTargets.J_eq`: atlas independence
   `tateP1_atlas_J`, conformality on chart targets `conformal_logRatio_weight`, metric
   independence `surfacePaperJ_metric_independent''`, `h⁰(O(−1)) = 0` from admissibility).
2. **(T1) Tate/P¹ models on targets.** `TateModelOnTargets` / `P1ModelOnTargets` ask equality of
   carrier, atlas, spin atlas and period/characteristic data (as a record with a *free* metric
   field), and agreement of the metric **weights on the chart targets only** with the grafted
   (resp. background) metric. The J-equality goes through `surfacePaperJ_congr`. The old
   predicates imply the new ones (`tateModel_onTargets`, `p1Model_onTargets`), and off-target
   changes of the metric are accepted (`tateModelOnTargets_offTarget`,
   `p1ModelOnTargets_offTarget`): the record-equality trap of the review is gone.
   `LowGenusModelsOnTargets` is restated with these predicates. **Genus one is J-level-robust:**
   the genus-1 fields take `GenusOneModel X := TateModelOnTargets X ∨ FlatTorusModel X`, and
   `GenusOneModel.J_eq_zero` proves `X.J = 0` for both (flat torus: `ForwardJorgensonM0v2Torus`,
   via `flatTorusPaperJ_eq_uncond`, atlas independence six → four charts and metric
   independence). This lets the genus-1 base `FlatTorus` of `PairZero.pairZero` qualify
   (`ForwardJorgensonM0v2PairZero.pairZero_base₁_genusOneModel`), which no record equality with
   `Fiber tateBase τ` could.
3. **Closure variant dropped.** The old `ClosureClause` is equivalent to C2 given the other
   hypotheses (review M1), so no `_closure` theorem is stated here. An honest geometric closure
   (genus-3 pairs produced by `IteratedPlumbing.closurePair` / `closurePair_hclose` through the
   pair producer) would only reach genus-2 surfaces that are fibres of the supplied (2,1) family,
   and needs full second-level Fay data for the closure pairs; it is not attempted in this pass.
   C2 remains a (flagged) field of `CitedDeligne`.
4. **C3 restricted to the supplied pairs.** `CitedJoLuOnPairs S : ∀ n, (S.geom n).pair.C3`,
   instead of the universal `CitedInputs.CitedInputC3` (which implies it,
   `citedJoLu_onPairs`). Status: **cited (+ compact-endpoint extension)** — Jorgenson–Lundelius
   / Thm 3.11 treat metrics hyperbolic near the cusps with cusped endpoints; the compact-endpoint
   form used here additionally needs the cusp-erasing step, which the paper does not state.
5. **Fibre markings only eventually.** `FayPairDataEv.I₁ / I₀ : ∀ᶠ m in atTop, ∃ I :
   FibreMarkingInput … m, (fibre characteristic = char(I)/2)`. Accordingly `CitedThetaEv` states
   the fibre genus and the fibre Riemann vanishing eventually *for every* fibre marking input
   (C5 is a statement about all markings). The fibre h⁰ = 0 is re-derived with eventual markings
   (`fay_fibre_eventually`), the C4 gate goes directly through
   `Gluing.theorem312Compact_of_flatConvexCapDoubleDifference`.
6. **Regression: the Tate spin characteristic.** `tate_spinQuadratic_core`: the spin quadratic
   form of `tateFiberSpin τ` on the Tate A-cycle (the neck core circle) is `0` (NS), so for every
   marking whose A-cycle is the core circle the A-part of the spin characteristic is
   `tateCharA τ` (`tate_spinChar_A`, proved). The B-part is stated precisely as the named
   proposition `TateSpinBPart` (not assumed anywhere in the theorem), and
   `tate_spinChar_of_BPart` / `tate_thetaCharNormSq_of_BPart` show that with it an admissible
   Tate fibre with a Tate marking satisfies the θ-norm clause of `TateModelOnTargets`.
7. Docstrings: see "Proved here" below (the fibres are admissible *eventually, given the fibre
   marking inputs and C5*, the closure claim is gone).

## Hypothesis structures (all `Prop`s about concrete objects)

* `SupplyOfPairs` (unchanged): for each `n` a geometric pair of genera (n + 2, n + 1).
* `FayBaseDataEv`: Fay data per pair, fibre marking inputs only eventually.
* `LowGenusModelsOnTargets`: the genus-1 surfaces used by the (2,1) and (3,2) pairs are Tate
  models on targets; the genus-0 base of the (2,1) pair is a P¹ model on targets.
* `CitedDeligne` (unchanged): C1 (genus ≥ 3, cited) and C2 (genus 2, flagged: true, but not
  covered by the cited Deligne 11.4).
* `CitedJoLuOnPairs`: C3 on the supplied pairs, cited (+ compact-endpoint extension).
* `CitedThetaEv`: C5 (theta package) on bases, on all eventual fibre markings, and on P¹.
* `GluingC4` (C4, target) or `GluingGate` (the double-difference input).

## Proved here (not assumed)

* C1′ on genus-one models (`GenusOneModel.J_eq_zero`: Tate models on targets and marked flat
  tori);
* J(P¹) = a(0) and the (2,1) genus-0 base value (`P1ModelOnTargets.J_eq`);
* admissibility of P¹ and of the bases; admissibility of the fibres eventually, from the
  eventual fibre marking inputs and C5;
* `CharacteristicMatchingNS`, the scalar and spin ζ(0) bridges, C4 from the gate in M0v2′;
* all pairs via `toThetaOneNodePairChar`, restricted to admissible surfaces, then
  `GenusLawCurves.theorem_3_13_curves`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v2

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Theta
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1 (ProjLine p1Atlas p1Spin p1RoundMetric p1PaperJ)
open ArithCoh.Jorgenson.ForwardJorgensonM0
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking

/-! ### (T1) Genus-1 models on chart targets -/

/-- The Tate fibre `Fiber tateBase τ` with Codex's differential atlas and plumbed spin atlas,
carrying an *arbitrary* metric `M` and period/characteristic data `(Ω, α, β)`. -/
def tateSurfaceWith (τ : Parameter) (M : AtlasMetric (tateDiffAtlas τ).chart) {κ : Type}
    [Fintype κ] [DecidableEq κ] (Ω : Matrix κ κ ℂ) (α β : κ → ℝ) : GeometricSurface where
  carrier := Fiber tateBase τ
  atlas := tateDiffAtlas τ
  spin := tateFiberSpin τ
  metric := M
  ι := κ
  period := Ω
  charα := α
  charβ := β

theorem tateSurfaceWith_J_def (τ : Parameter) (M : AtlasMetric (tateDiffAtlas τ).chart)
    {κ : Type} [Fintype κ] [DecidableEq κ] (Ω : Matrix κ κ ℂ) (α β : κ → ℝ) :
    (tateSurfaceWith τ M Ω α β).J = surfacePaperJ (tateDiffAtlas τ) (tateFiberSpin τ) M Ω α β :=
  rfl

/-- **Tate model on targets.** `X` has the carrier, atlas and spin atlas of the Tate fibre
`Fiber tateBase τ` (as a record whose metric field is free), its metric weights agree **on the
chart targets** with Codex's grafted metric of some background `A`, and its period /
characteristic data have the θ-norm of the Tate marking `((τ′), tate characteristic)`. -/
def TateModelOnTargets (X : GeometricSurface) : Prop :=
  ∃ (τ : Parameter) (A : AtlasMetric (baseMetricChart (X := ProjLine)))
    (M : AtlasMetric (tateDiffAtlas τ).chart) (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (Ω : Matrix κ κ ℂ) (α β : κ → ℝ),
    X = tateSurfaceWith τ M Ω α β ∧
    (∀ i z, z ∈ ((tateDiffAtlas τ).chart i).target →
      M.weight i z = (tateGrafted τ A).weight i z) ∧
    thetaCharNormSq Ω α β = thetaCharNormSq (tateOmega τ) (tateCharA τ) (tateCharB τ)

/-- **J = 0 on Tate models on targets** (`surfacePaperJ_congr` + C1′
`tate_plumbingPaperJ_eq_zero_uncond`). -/
theorem TateModelOnTargets.J_eq_zero {X : GeometricSurface} (h : TateModelOnTargets X) :
    X.J = 0 := by
  obtain ⟨τ, A, M, κ, _, _, Ω, α, β, rfl, hM, hθ⟩ := h
  rw [tateSurfaceWith_J_def, surfacePaperJ_congr (tateDiffAtlas τ) (tateFiberSpin τ) hM,
    ← tateSurface_J τ A]
  exact surfacePaperJ_theta_congr _ _ _ hθ

/-- The old (record-equality) Tate model is a Tate model on targets. -/
theorem tateModel_onTargets {X : GeometricSurface} (h : TateModel X) : TateModelOnTargets X := by
  obtain ⟨τ, A, κ, _, _, Ω, α, β, rfl, hθ⟩ := h
  exact ⟨τ, A, tateGrafted τ A, κ, inferInstance, inferInstance, Ω, α, β, rfl,
    fun _ _ _ => rfl, hθ⟩

/-- **Robustness (review T1).** Changing the grafted metric arbitrarily off the chart targets
still gives a Tate model on targets (the old `TateModel` rejects such metrics). -/
theorem tateModelOnTargets_offTarget (τ : Parameter)
    (A : AtlasMetric (baseMetricChart (X := ProjLine))) (r : ℝ) :
    TateModelOnTargets (tateSurfaceWith τ (offTargetMetric (tateGrafted τ A) r) (tateOmega τ)
      (tateCharA τ) (tateCharB τ)) := by
  classical
  refine ⟨τ, A, _, Fin 1, inferInstance, inferInstance, _, _, _, rfl, fun i z hz => ?_, rfl⟩
  change (if z ∈ ((tateDiffAtlas τ).chart i).target then (tateGrafted τ A).weight i z else r) = _
  rw [if_pos hz]

/-- The plumbed Tate fibre with the grafted metric is a Tate model on targets as soon as its
period/characteristic data have the Tate θ-norm. -/
theorem tateModelOnTargets_fibreSurface (τ : Parameter)
    (A : AtlasMetric (baseMetricChart (X := ProjLine))) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Ω : Matrix κ κ ℂ) (α β : κ → ℝ)
    (hθ : thetaCharNormSq Ω α β = thetaCharNormSq (tateOmega τ) (tateCharA τ) (tateCharB τ)) :
    TateModelOnTargets (fibreSurface tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁
      tateP1_he₂ tateP1_hcharts A Ω α β) :=
  ⟨τ, A, tateGrafted τ A, κ, inferInstance, inferInstance, Ω, α, β, rfl, fun _ _ _ => rfl, hθ⟩

/-- **Genus-one models** (coordinator revision): the genus-1 surfaces accepted by M0v2 are the
Tate models on targets (plumbed P¹'s) **or** the marked flat tori (`FlatTorusModel`, the genus-1
base of `PairZero.pairZero`). Both are concrete; J = 0 is *proved* for both
(`GenusOneModel.J_eq_zero`), the flat torus via `flatTorusPaperJ_eq_uncond`, atlas and metric
independence. -/
def GenusOneModel (X : GeometricSurface) : Prop := TateModelOnTargets X ∨ FlatTorusModel X

/-- **Genus-one vanishing**, given `h⁰(S) = 0` (part of `Admissible`; only the flat-torus case
uses it). -/
theorem GenusOneModel.J_eq_zero {X : GeometricSurface} (h : GenusOneModel X)
    (h0 : (spinCocycle X.spin).h0 = 0) : X.J = 0 := by
  rcases h with h | h
  · exact h.J_eq_zero
  · exact h.J_eq_zero h0

/-- P¹ in the four-chart atlas `tateP1Atlas` with S = O(−1), an arbitrary metric `M` and
period/characteristic data. -/
def p1SurfaceWith (M : AtlasMetric tateP1Atlas.chart) {κ : Type} [Fintype κ] [DecidableEq κ]
    (Ω : Matrix κ κ ℂ) (α β : κ → ℝ) : GeometricSurface where
  carrier := ProjLine
  atlas := tateP1Atlas
  spin := tateP1Spin
  metric := M
  ι := κ
  period := Ω
  charα := α
  charβ := β

/-- **P¹ model on targets.** `X` has the carrier `ProjLine`, the four-chart atlas `tateP1Atlas`
(carrying the marked charts of `tateBase`), the spin atlas `tateP1Spin` and an empty marking; its
metric weights agree on the chart targets with a background metric `A₀` read on that atlas.
(The J computation `P1ModelOnTargets.J_eq` does not even use the agreement clause.) -/
def P1ModelOnTargets (X : GeometricSurface) : Prop :=
  ∃ (A₀ : AtlasMetric (baseMetricChart (X := ProjLine))) (M : AtlasMetric tateP1Atlas.chart)
    (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (_ : IsEmpty κ) (Ω : Matrix κ κ ℂ)
    (α β : κ → ℝ),
    X = p1SurfaceWith M Ω α β ∧
    ∀ i z, z ∈ (tateP1Atlas.chart i).target →
      M.weight i z = (CitedInputs.baseAtlasMetric tateP1Atlas tateP1_hcharts A₀).weight i z

/-- **J of every P¹ model on targets is J(P¹)**, given `h⁰(O(−1)) = 0` on the four-chart atlas:
`M = e^Φ µ_ah` on targets with `Φ = log(M/µ_ah)` (`conformal_logRatio_weight`), J only sees
targets (`surfacePaperJ_congr`), metric independence (`surfacePaperJ_metric_independent''`) and
atlas independence (`tateP1_atlas_J`). -/
theorem P1ModelOnTargets.J_eq (h0 : (spinCocycle tateP1Spin).h0 = 0) {X : GeometricSurface}
    (hX : P1ModelOnTargets X) : X.J = p1Surface.J := by
  obtain ⟨_, M, κ, _, _, _, Ω, α, β, rfl, -⟩ := hX
  have hW : ∀ i z, z ∈ (tateP1Atlas.chart i).target → M.weight i z =
      (conformalAtlasMetric tateP1Atlas tateP1RoundMetric
        (logRatioWeight tateP1Atlas M tateP1RoundMetric)).weight i z :=
    fun i _ hz => (conformal_logRatio_weight tateP1Atlas M tateP1RoundMetric i hz).symm
  have h0' := (zeroModeCard_eq_h0 (spinLineAtlas tateP1Spin) (spinAnalyticPartition tateP1Spin)
    (spinAnalyticArea tateP1Spin tateP1RoundMetric)
    (spinAnalyticMetric tateP1Spin tateP1RoundMetric)).trans h0
  change surfacePaperJ tateP1Atlas tateP1Spin M Ω α β = p1PaperJ
  rw [surfacePaperJ_congr tateP1Atlas tateP1Spin hW,
    surfacePaperJ_metric_independent'' tateP1Atlas tateP1Spin tateP1RoundMetric _ inferInstance
      h0' Ω α β, ← tateP1_atlas_J]
  exact surfacePaperJ_theta_congr _ _ _
    (by rw [thetaCharNormSq_of_isEmpty, thetaCharNormSq_of_isEmpty])

theorem P1ModelOnTargets.J_eq_of_admissible {X : GeometricSurface} (hX : P1ModelOnTargets X)
    (hA : Admissible X) : X.J = p1Surface.J := by
  obtain ⟨A₀, M, κ, _, _, _, Ω, α, β, rfl, hM⟩ := hX
  exact P1ModelOnTargets.J_eq hA.2.1
    ⟨A₀, M, κ, inferInstance, inferInstance, inferInstance, Ω, α, β, rfl, hM⟩

/-- The old (record-equality) P¹ model is a P¹ model on targets. -/
theorem p1Model_onTargets {X : GeometricSurface} (h : P1Model X) : P1ModelOnTargets X := by
  obtain ⟨A₀, κ, _, _, _, Ω, α, β, rfl⟩ := h
  exact ⟨A₀, _, κ, inferInstance, inferInstance, inferInstance, Ω, α, β, rfl, fun _ _ _ => rfl⟩

/-- **Robustness (review T1)** for P¹: off-target changes of the metric are accepted. -/
theorem p1ModelOnTargets_offTarget (A₀ : AtlasMetric (baseMetricChart (X := ProjLine))) (r : ℝ) :
    P1ModelOnTargets (p1SurfaceWith
      (offTargetMetric (CitedInputs.baseAtlasMetric tateP1Atlas tateP1_hcharts A₀) r)
      (0 : Matrix (Fin 0) (Fin 0) ℂ) 0 0) := by
  classical
  refine ⟨A₀, _, Fin 0, inferInstance, inferInstance, inferInstance, _, _, _, rfl,
    fun i z hz => ?_⟩
  change (if z ∈ (tateP1Atlas.chart i).target then
    (CitedInputs.baseAtlasMetric tateP1Atlas tateP1_hcharts A₀).weight i z else r) = _
  rw [if_pos hz]

/-! ### (6) Regression: the spin characteristic of the Tate fibre -/

section TateSpinRegression

/-- The Tate A-cycle: the core circle of the neck of `Fiber tateBase τ`. -/
abbrev tateCoreLoop (τ : Parameter) : ArithCoh.Theta.EmbeddedLoop (tateDiffAtlas τ) :=
  coreLoop tateBase τ tateP1Atlas tateP1_hcharts (tateP1_he₁ ▸ tateP1_hcharts tateE1)
    (tateP1_he₂ ▸ tateP1_hcharts tateE2)

/-- **NS along the Tate A-cycle.** The spin quadratic form of Codex's plumbed spin structure on
the Tate fibre vanishes on the core circle. -/
theorem tate_spinQuadratic_core (τ : Parameter) :
    ArithCoh.Theta.spinQuadratic (tateDiffAtlas τ) (spinCocycle (tateFiberSpin τ))
      (spinData_spinCocycle (tateFiberSpin τ)) (tateCoreLoop τ).toImmersedLoop = 0 := by
  haveI := tateFiber_connected τ
  rw [spinQuadratic_spinCocycle_eq_one]
  exact coreLoop_spinQuadraticOf_one _ _ _ _ _ _ _

/-- **A-part of the regression.** For every marking of the Tate fibre whose A-cycle is the core
circle, the A-part `ε.1/2` of the spin characteristic of `tateFiberSpin τ` is the Tate
characteristic `tateCharA τ = (genusOneSpinCharacteristic (tateSpinKind τ)).1 = 0`. -/
theorem tate_spinChar_A (τ : Parameter)
    (m : ArithCoh.Theta.SymplecticMarking (tateDiffAtlas τ) (Fin 1))
    (hm : m.a 0 = tateCoreLoop τ) (ε : ArithCoh.Theta.HalfChar (Fin 1))
    (hε : ArithCoh.Theta.IsSpinCharacteristic (tateDiffAtlas τ) m
      (spinCocycle (tateFiberSpin τ)) (spinData_spinCocycle (tateFiberSpin τ)) ε) :
    (fun i => ((ε.1 i).val : ℝ) / 2) = tateCharA τ := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have h1 : ε.1 0 = 0 := by
    rw [hε]
    change ArithCoh.Theta.spinQuadratic _ _ _ (m.a 0).toImmersedLoop = 0
    rw [hm]
    exact tate_spinQuadratic_core τ
  have h2 : tateCharA τ 0 = 0 := by
    change (genusOneSpinCharacteristic (tateSpinKind τ)).1 = 0
    rw [tateSpinKind_characteristic]
  rw [h1, h2]
  simp

/-- A **Tate marking**: a marking of the Tate fibre whose A-cycle is the core circle and whose
period matrix is the Tate period `(τ′)`. -/
structure IsTateMarking (τ : Parameter)
    (m : ArithCoh.Theta.SymplecticMarking (tateDiffAtlas τ) (Fin 1)) : Prop where
  a_core : m.a 0 = tateCoreLoop τ
  period : ArithCoh.Theta.periodMatrix (tateDiffAtlas τ) m = tateOmega τ

/-- **B-part of the regression (stated, not proved; not a hypothesis of M0v2).** On every Tate
marking, the spin quadratic form of `tateFiberSpin τ` on the B-cycle is `0` if
`tateDelta τ = true` (kind `.diagonal`, characteristic `[0,0]`) and `1` if `tateDelta τ = false`
(kind `.x`, characteristic `[0,½]`), i.e. its half is `tateCharB τ`. This is the identification of
the Theta package's `spinQuadratic` with the torus spin line `torusSpin true (tateDelta τ)`
(`TateSpinIdentification`) along the B-cycle (review G7 / M3(e)). -/
def TateSpinBPart : Prop :=
  ∀ (τ : Parameter) (m : ArithCoh.Theta.SymplecticMarking (tateDiffAtlas τ) (Fin 1)),
    IsTateMarking τ m →
      ArithCoh.Theta.spinQuadratic (tateDiffAtlas τ) (spinCocycle (tateFiberSpin τ))
        (spinData_spinCocycle (tateFiberSpin τ)) (m.b 0).toImmersedLoop =
        if tateDelta τ then 0 else 1

/-- With the B-part, the spin characteristic of the Tate fibre on a Tate marking is the Tate
characteristic. -/
theorem tate_spinChar_of_BPart (hB : TateSpinBPart) (τ : Parameter)
    (m : ArithCoh.Theta.SymplecticMarking (tateDiffAtlas τ) (Fin 1)) (hm : IsTateMarking τ m)
    (ε : ArithCoh.Theta.HalfChar (Fin 1))
    (hε : ArithCoh.Theta.IsSpinCharacteristic (tateDiffAtlas τ) m
      (spinCocycle (tateFiberSpin τ)) (spinData_spinCocycle (tateFiberSpin τ)) ε) :
    (fun i => ((ε.1 i).val : ℝ) / 2) = tateCharA τ ∧
      (fun i => ((ε.2 i).val : ℝ) / 2) = tateCharB τ := by
  refine ⟨tate_spinChar_A τ m hm.a_core ε hε, funext fun i => ?_⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have h1 : ε.2 0 = if tateDelta τ then 0 else 1 := by
    rw [hε]
    exact hB τ m hm
  have h2 : tateCharB τ 0 = if tateDelta τ then 0 else 1 / 2 := by
    change (genusOneSpinCharacteristic (tateSpinKind τ)).2 = _
    rw [tateSpinKind_characteristic]
  rw [h1, h2]
  cases tateDelta τ
  · simp [ZMod.val_one]
  · simp

/-- **Consistency of `Admissible` with `TateModelOnTargets`.** With the B-part, the period and
characteristic data that admissibility attaches to a Tate fibre via a Tate marking have the
Tate θ-norm, i.e. satisfy the θ-norm clause of `TateModelOnTargets`. -/
theorem tate_thetaCharNormSq_of_BPart (hB : TateSpinBPart) (τ : Parameter)
    (m : ArithCoh.Theta.SymplecticMarking (tateDiffAtlas τ) (Fin 1)) (hm : IsTateMarking τ m)
    (ε : ArithCoh.Theta.HalfChar (Fin 1))
    (hε : ArithCoh.Theta.IsSpinCharacteristic (tateDiffAtlas τ) m
      (spinCocycle (tateFiberSpin τ)) (spinData_spinCocycle (tateFiberSpin τ)) ε) :
    thetaCharNormSq (ArithCoh.Theta.periodMatrix (tateDiffAtlas τ) m)
        (fun i => ((ε.1 i).val : ℝ) / 2) (fun i => ((ε.2 i).val : ℝ) / 2) =
      thetaCharNormSq (tateOmega τ) (tateCharA τ) (tateCharB τ) := by
  obtain ⟨ha, hb⟩ := tate_spinChar_of_BPart hB τ m hm ε hε
  rw [hm.period, ha, hb]

end TateSpinRegression

/-! ### (5) Fibre facts from eventual fibre markings -/

section Member

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X] [PreconnectedSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X))) (Q : SpinAtlas S) (e₁ e₂ : S.ι)
  (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
  {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (D : FixedBPeriodData N r hr hr1)
  (m : ArithCoh.Theta.SymplecticMarking S ι)

/-- **Fibre facts at Fay indices, from eventual fibre markings.** Eventually there is a fibre
marking input `I` with genus = rank, `h⁰(S) = 0` on the fibre (base Riemann vanishing and
`h⁰ = 0` give `θ[char I](0, Ω_n) ≠ 0`, fibre Riemann vanishing gives `h⁰ = 0`) and the fibre
characteristic `char(I)/2`. -/
theorem fay_fibre_eventually
    (hm : ArithCoh.Theta.GenusEqMarkingCard S m)
    (hΩ : D.oldPeriodMatrix = ArithCoh.Theta.periodMatrix S m)
    (hV : ArithCoh.Theta.SpinThetaVanishing S m (spinCocycle Q) (spinData_spinCocycle Q))
    (ε₀ : ArithCoh.Theta.HalfChar ι)
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) ε₀)
    (hbase : CitedInputs.BaseSpinNoHarmonic S hcharts A Q)
    (fα fβ : ι ⊕ Unit → ℝ)
    (hI : ∀ᶠ n in atTop, ∃ I : FibreMarkingInput hcharts he₁ he₂ N D m n,
      fα = (fun j => (((I.char Q).1 j).val : ℝ) / 2) ∧
        fβ = (fun j => (((I.char Q).2 j).val : ℝ) / 2))
    (hmF : ∀ᶠ n in atTop, ∀ I : FibreMarkingInput hcharts he₁ he₂ N D m n,
      ArithCoh.Theta.GenusEqMarkingCard _ I.marking)
    (hVF : ∀ᶠ n in atTop, ∀ I : FibreMarkingInput hcharts he₁ he₂ N D m n,
      ArithCoh.Theta.SpinThetaVanishing _ I.marking
        (spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))
        (spinData_spinCocycle (plumbingSpinAtlas B (N.parameter n) S Q e₁ e₂ he₁ he₂ hcharts))) :
    ∀ᶠ n in atTop, ∃ I : FibreMarkingInput hcharts he₁ he₂ N D m n,
      ArithCoh.Theta.GenusEqMarkingCard _ I.marking ∧
      ArithCoh.Jorgenson.Gluing.FibreSpinNoHarmonic B (N.parameter n) S hcharts A Q e₁ e₂
        he₁ he₂ ∧
      fα = (fun j => (((I.char Q).1 j).val : ℝ) / 2) ∧
      fβ = (fun j => (((I.char Q).2 j).val : ℝ) / 2) := by
  filter_upwards [hI, hmF, hVF,
    ThetaCharDegenerationFibre.eventually_fibreHalfCharTheta_ne_zero B S hcharts A Q e₁ e₂ he₁ he₂
      N D m hm hΩ hV ε₀ hε hbase] with n hIn hmFn hVFn hθ
  obtain ⟨I, hfa, hfb⟩ := hIn
  refine ⟨I, hmFn I, ?_, hfa, hfb⟩
  have hθ' : (I.char Q).theta (ArithCoh.Theta.periodMatrix _ I.marking) 0 ≠ 0 := by
    rw [← I.bPeriodMatrix_eq]
    exact hθ (I.char Q) (I.char_node Q) (I.restrictChar_char Q ε₀ hε)
  have h0 := (hVFn I (I.char Q) (I.isSpinCharacteristic_char Q)).mpr hθ'
  unfold ArithCoh.Jorgenson.Gluing.FibreSpinNoHarmonic
  exact (isEmpty_zeroIndex_iff_h0_eq_zero _ _ _ _).mpr h0

/-- **Eventual fibre facts at the pair's own parameters `τ n`** (Fay index `n + k`). -/
theorem member_fibre_eventually_ev (k : ℕ) (τ : ℕ → Parameter)
    (hτ : ∀ n, N.parameter (n + k) = τ n) (fα fβ : ι ⊕ Unit → ℝ)
    (hF : ∀ᶠ n in atTop, ∃ I : FibreMarkingInput hcharts he₁ he₂ N D m n,
      ArithCoh.Theta.GenusEqMarkingCard _ I.marking ∧
      ArithCoh.Jorgenson.Gluing.FibreSpinNoHarmonic B (N.parameter n) S hcharts A Q e₁ e₂
        he₁ he₂ ∧
      fα = (fun j => (((I.char Q).1 j).val : ℝ) / 2) ∧
      fβ = (fun j => (((I.char Q).2 j).val : ℝ) / 2)) :
    ∀ᶠ n in atTop,
      Admissible (fibreSurface B (τ n) S Q e₁ e₂ he₁ he₂ hcharts A
        (N.bPeriodMatrix D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) (n + k)) fα fβ) ∧
      (∃ mF : ArithCoh.Theta.SymplecticMarking
          (fibreSurface B (τ n) S Q e₁ e₂ he₁ he₂ hcharts A
            (N.bPeriodMatrix D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) (n + k))
            fα fβ).atlas (ι ⊕ Unit),
        ArithCoh.Theta.GenusEqMarkingCard _ mF) ∧
      ArithCoh.Jorgenson.Gluing.FibreSpinNoHarmonic B (τ n) S hcharts A Q e₁ e₂ he₁ he₂ := by
  have h := (tendsto_add_atTop_nat k).eventually hF
  filter_upwards [h] with n hn
  obtain ⟨I, hmF, hNH, hfa, hfb⟩ := hn
  rw [← hτ n]
  exact ⟨fibreSurface_admissible B S hcharts A Q e₁ e₂ he₁ he₂ N D m (n + k) I hmF hNH fα fβ
      hfa hfb, ⟨I.marking, hmF⟩, hNH⟩

end Member

/-! ## The hypothesis structures of M0v2 -/

/-- **Fixed-base (Fay) data of one pair, fibre markings eventually.** As `FayPairData`, except
that the fibre marking inputs are only asked eventually: `I₁ : ∀ᶠ m in atTop, ∃ I :
FibreMarkingInput … m, (fibre characteristic = char(I)/2)` (this replaces `I₁ : ∀ m, …` and
`hfc₁`). The fibre characteristic `fibreα₁, fibreβ₁` is a fixed field of the pair, so its node
B-value must be eventually constant (review m4: τ in one sign class of `tateDelta`-type data). -/
structure FayPairDataEv {n : ℕ} (G : GeometricPairData n) where
  r₁ : ℝ
  hr₁ : 1 / 4 < r₁
  hr1₁ : r₁ < 1
  N₁ : NormalizedSeedCollection (ι := G.ι₁) G.pair.B₁ G.pair.S₁ G.pair.e₁₁ G.pair.e₂₁
  P₁ : FixedBPeriodData N₁ r₁ hr₁ hr1₁
  k₁ : ℕ
  hτ₁ : ∀ m, N₁.parameter (m + k₁) = G.pair.τ m
  mB₁ : ArithCoh.Theta.SymplecticMarking G.pair.S₁ G.ι₁
  hΩ₁ : P₁.oldPeriodMatrix = ArithCoh.Theta.periodMatrix G.pair.S₁ mB₁
  ε₁ : ArithCoh.Theta.HalfChar G.ι₁
  hε₁ : ArithCoh.Theta.IsSpinCharacteristic G.pair.S₁ mB₁ (spinCocycle G.pair.Q₁)
    (spinData_spinCocycle G.pair.Q₁) ε₁
  hb₁ : G.pair.baseα₁ = (fun i => ((ε₁.1 i).val : ℝ) / 2) ∧
    G.pair.baseβ₁ = (fun i => ((ε₁.2 i).val : ℝ) / 2)
  I₁ : ∀ᶠ m in atTop, ∃ I : FibreMarkingInput G.pair.hcharts₁ G.pair.he₁₁ G.pair.he₂₁ N₁ P₁ mB₁ m,
    G.pair.fibreα₁ = (fun j => (((I.char G.pair.Q₁).1 j).val : ℝ) / 2) ∧
    G.pair.fibreβ₁ = (fun j => (((I.char G.pair.Q₁).2 j).val : ℝ) / 2)
  r₀ : ℝ
  hr₀ : 1 / 4 < r₀
  hr1₀ : r₀ < 1
  N₀ : NormalizedSeedCollection (ι := G.ι₀) G.pair.B₀ G.pair.S₀ G.pair.e₁₀ G.pair.e₂₀
  P₀ : FixedBPeriodData N₀ r₀ hr₀ hr1₀
  k₀ : ℕ
  hτ₀ : ∀ m, N₀.parameter (m + k₀) = G.pair.τ m
  mB₀ : ArithCoh.Theta.SymplecticMarking G.pair.S₀ G.ι₀
  hΩ₀ : P₀.oldPeriodMatrix = ArithCoh.Theta.periodMatrix G.pair.S₀ mB₀
  ε₀ : ArithCoh.Theta.HalfChar G.ι₀
  hε₀ : ArithCoh.Theta.IsSpinCharacteristic G.pair.S₀ mB₀ (spinCocycle G.pair.Q₀)
    (spinData_spinCocycle G.pair.Q₀) ε₀
  hb₀ : G.pair.baseα₀ = (fun i => ((ε₀.1 i).val : ℝ) / 2) ∧
    G.pair.baseβ₀ = (fun i => ((ε₀.2 i).val : ℝ) / 2)
  I₀ : ∀ᶠ m in atTop, ∃ I : FibreMarkingInput G.pair.hcharts₀ G.pair.he₁₀ G.pair.he₂₀ N₀ P₀ mB₀ m,
    G.pair.fibreα₀ = (fun j => (((I.char G.pair.Q₀).1 j).val : ℝ) / 2) ∧
    G.pair.fibreβ₀ = (fun j => (((I.char G.pair.Q₀).2 j).val : ℝ) / 2)

/-- The old Fay data (fibre markings at every index) give the eventual ones. -/
def fayPairData_toEv {n : ℕ} {G : GeometricPairData n} (D : FayPairData G) : FayPairDataEv G where
  r₁ := D.r₁
  hr₁ := D.hr₁
  hr1₁ := D.hr1₁
  N₁ := D.N₁
  P₁ := D.P₁
  k₁ := D.k₁
  hτ₁ := D.hτ₁
  mB₁ := D.mB₁
  hΩ₁ := D.hΩ₁
  ε₁ := D.ε₁
  hε₁ := D.hε₁
  hb₁ := D.hb₁
  I₁ := D.hfc₁.mono fun m h => ⟨D.I₁ m, h⟩
  r₀ := D.r₀
  hr₀ := D.hr₀
  hr1₀ := D.hr1₀
  N₀ := D.N₀
  P₀ := D.P₀
  k₀ := D.k₀
  hτ₀ := D.hτ₀
  mB₀ := D.mB₀
  hΩ₀ := D.hΩ₀
  ε₀ := D.ε₀
  hε₀ := D.hε₀
  hb₀ := D.hb₀
  I₀ := D.hfc₀.mono fun m h => ⟨D.I₀ m, h⟩

/-- **`FayBaseDataEv`**: eventual fixed-base data of every supplied pair. -/
structure FayBaseDataEv (S : SupplyOfPairs) where
  fay : ∀ n, FayPairDataEv (S.geom n)

def fayBaseData_toEv {S : SupplyOfPairs} (F : FayBaseData S) : FayBaseDataEv S :=
  ⟨fun n => fayPairData_toEv (F.fay n)⟩

/-- **`CitedThetaEv`** (C5, the classical theta package): on the bases `GenusEqMarkingCard`,
`SpinThetaVanishing` and `h⁰(X′, S) = 0`; on the fibres, eventually, `GenusEqMarkingCard` and
`SpinThetaVanishing` **for every** fibre marking input (Riemann vanishing holds for every
symplectic marking; `GenusEqMarkingCard` does not depend on the marking); for P¹ an (empty)
marking with `GenusEqMarkingCard` and `h⁰(O(−1)) = 0`. -/
structure CitedThetaEv (S : SupplyOfPairs) (F : FayBaseDataEv S) where
  hm₁ : ∀ n, ArithCoh.Theta.GenusEqMarkingCard (S.geom n).pair.S₁ (F.fay n).mB₁
  hm₀ : ∀ n, ArithCoh.Theta.GenusEqMarkingCard (S.geom n).pair.S₀ (F.fay n).mB₀
  hV₁ : ∀ n, ArithCoh.Theta.SpinThetaVanishing (S.geom n).pair.S₁ (F.fay n).mB₁
    (spinCocycle (S.geom n).pair.Q₁) (spinData_spinCocycle (S.geom n).pair.Q₁)
  hV₀ : ∀ n, ArithCoh.Theta.SpinThetaVanishing (S.geom n).pair.S₀ (F.fay n).mB₀
    (spinCocycle (S.geom n).pair.Q₀) (spinData_spinCocycle (S.geom n).pair.Q₀)
  hS₁ : ∀ n, CitedInputs.BaseSpinNoHarmonic (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁
    (S.geom n).pair.A₁ (S.geom n).pair.Q₁
  hS₀ : ∀ n, CitedInputs.BaseSpinNoHarmonic (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀
    (S.geom n).pair.A₀ (S.geom n).pair.Q₀
  hmF₁ : ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (S.geom n).pair.hcharts₁
      (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (F.fay n).N₁ (F.fay n).P₁ (F.fay n).mB₁ m,
    ArithCoh.Theta.GenusEqMarkingCard _ I.marking
  hmF₀ : ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (S.geom n).pair.hcharts₀
      (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (F.fay n).N₀ (F.fay n).P₀ (F.fay n).mB₀ m,
    ArithCoh.Theta.GenusEqMarkingCard _ I.marking
  hVF₁ : ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (S.geom n).pair.hcharts₁
      (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (F.fay n).N₁ (F.fay n).P₁ (F.fay n).mB₁ m,
    ArithCoh.Theta.SpinThetaVanishing _ I.marking
      (spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₁ ((F.fay n).N₁.parameter m)
        (S.geom n).pair.S₁ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
        (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.hcharts₁))
      (spinData_spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₁ ((F.fay n).N₁.parameter m)
        (S.geom n).pair.S₁ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
        (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.hcharts₁))
  hVF₀ : ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (S.geom n).pair.hcharts₀
      (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (F.fay n).N₀ (F.fay n).P₀ (F.fay n).mB₀ m,
    ArithCoh.Theta.SpinThetaVanishing _ I.marking
      (spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₀ ((F.fay n).N₀.parameter m)
        (S.geom n).pair.S₀ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀
        (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (S.geom n).pair.hcharts₀))
      (spinData_spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₀ ((F.fay n).N₀.parameter m)
        (S.geom n).pair.S₀ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀
        (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (S.geom n).pair.hcharts₀))
  mP1 : ArithCoh.Theta.SymplecticMarking p1Atlas (Fin 0)
  hmP1 : ArithCoh.Theta.GenusEqMarkingCard p1Atlas mP1
  p1_h0 : (spinCocycle p1Spin).h0 = 0

/-- **`CitedJoLuOnPairs`** (C3, Jorgenson–Lundelius relative O-theory, Thm 3.11): the
compact-endpoint relation `C3` **on the supplied pairs only**. Status: *cited (+ compact-endpoint
extension)*: the citation covers metrics hyperbolic near the cusps with cusped endpoints; the
compact-endpoint form for these smooth grafted metrics needs the cusp-erasing step in addition. -/
structure CitedJoLuOnPairs (S : SupplyOfPairs) where
  c3 : ∀ n, (S.geom n).pair.C3

/-- The universal `CitedInputC3` implies the restricted C3. -/
def citedJoLu_onPairs (Jo : CitedJoLu) (S : SupplyOfPairs) : CitedJoLuOnPairs S :=
  ⟨fun n => (S.geom n).pair.c3_of_citedInputC3 Jo.c3⟩

/-- **Low-genus adaptation of the supply, on targets.** The genus-1 surfaces used by the pairs
(the fibres of the genus-1 family of the (2,1) pair, eventually; the genus-1 base of the (2,1)
pair; the genus-1 base of the (3,2) pair) are genus-one models (`GenusOneModel`: a Tate model on
targets or a marked flat torus model), and the genus-0 base of the (2,1) pair is a P¹ model on
targets. (Field names kept from M0.) -/
structure LowGenusModelsOnTargets (S : SupplyOfPairs) (F : FayBaseDataEv S) where
  tate21F₀ : ∀ᶠ m in atTop, GenusOneModel
    ((S.geom 0).pair.fibre₀ (F.fay 0).N₀ (F.fay 0).P₀ (F.fay 0).k₀ m)
  tate21B₁ : GenusOneModel ((S.geom 0).pair.base₁ (F.fay 0).N₁ (F.fay 0).P₁)
  tate32B₀ : GenusOneModel ((S.geom 1).pair.base₀ (F.fay 1).N₀ (F.fay 1).P₀)
  p1B₀ : P1ModelOnTargets ((S.geom 0).pair.base₀ (F.fay 0).N₀ (F.fay 0).P₀)

/-- The old low-genus models give the new ones. -/
def lowGenusModels_onTargets {S : SupplyOfPairs} {F : FayBaseData S} (L : LowGenusModels S F) :
    LowGenusModelsOnTargets S (fayBaseData_toEv F) where
  tate21F₀ := L.tate21F₀.mono fun _ h => Or.inl (tateModel_onTargets h)
  tate21B₁ := Or.inl (tateModel_onTargets L.tate21B₁)
  tate32B₀ := Or.inl (tateModel_onTargets L.tate32B₀)
  p1B₀ := p1Model_onTargets L.p1B₀

/-! ## The producer -/

section Producer

variable {n : ℕ} (G : GeometricPairData n) (D : FayPairDataEv G)

variable (hm₁ : ArithCoh.Theta.GenusEqMarkingCard G.pair.S₁ D.mB₁)
  (hm₀ : ArithCoh.Theta.GenusEqMarkingCard G.pair.S₀ D.mB₀)
  (hV₁ : ArithCoh.Theta.SpinThetaVanishing G.pair.S₁ D.mB₁ (spinCocycle G.pair.Q₁)
    (spinData_spinCocycle G.pair.Q₁))
  (hV₀ : ArithCoh.Theta.SpinThetaVanishing G.pair.S₀ D.mB₀ (spinCocycle G.pair.Q₀)
    (spinData_spinCocycle G.pair.Q₀))
  (hS₁ : CitedInputs.BaseSpinNoHarmonic G.pair.S₁ G.pair.hcharts₁ G.pair.A₁ G.pair.Q₁)
  (hS₀ : CitedInputs.BaseSpinNoHarmonic G.pair.S₀ G.pair.hcharts₀ G.pair.A₀ G.pair.Q₀)
  (hmF₁ : ∀ᶠ m in atTop, ∀ I : FibreMarkingInput G.pair.hcharts₁ G.pair.he₁₁ G.pair.he₂₁
    D.N₁ D.P₁ D.mB₁ m, ArithCoh.Theta.GenusEqMarkingCard _ I.marking)
  (hmF₀ : ∀ᶠ m in atTop, ∀ I : FibreMarkingInput G.pair.hcharts₀ G.pair.he₁₀ G.pair.he₂₀
    D.N₀ D.P₀ D.mB₀ m, ArithCoh.Theta.GenusEqMarkingCard _ I.marking)
  (hVF₁ : ∀ᶠ m in atTop, ∀ I : FibreMarkingInput G.pair.hcharts₁ G.pair.he₁₁ G.pair.he₂₁
    D.N₁ D.P₁ D.mB₁ m, ArithCoh.Theta.SpinThetaVanishing _ I.marking
    (spinCocycle (plumbingSpinAtlas G.pair.B₁ (D.N₁.parameter m) G.pair.S₁ G.pair.Q₁
      G.pair.e₁₁ G.pair.e₂₁ G.pair.he₁₁ G.pair.he₂₁ G.pair.hcharts₁))
    (spinData_spinCocycle (plumbingSpinAtlas G.pair.B₁ (D.N₁.parameter m) G.pair.S₁ G.pair.Q₁
      G.pair.e₁₁ G.pair.e₂₁ G.pair.he₁₁ G.pair.he₂₁ G.pair.hcharts₁)))
  (hVF₀ : ∀ᶠ m in atTop, ∀ I : FibreMarkingInput G.pair.hcharts₀ G.pair.he₁₀ G.pair.he₂₀
    D.N₀ D.P₀ D.mB₀ m, ArithCoh.Theta.SpinThetaVanishing _ I.marking
    (spinCocycle (plumbingSpinAtlas G.pair.B₀ (D.N₀.parameter m) G.pair.S₀ G.pair.Q₀
      G.pair.e₁₀ G.pair.e₂₀ G.pair.he₁₀ G.pair.he₂₀ G.pair.hcharts₀))
    (spinData_spinCocycle (plumbingSpinAtlas G.pair.B₀ (D.N₀.parameter m) G.pair.S₀ G.pair.Q₀
      G.pair.e₁₀ G.pair.e₂₀ G.pair.he₁₀ G.pair.he₂₀ G.pair.hcharts₀)))

include hm₁ hV₁ hS₁ hmF₁ hVF₁ in
/-- Eventual facts on the genus-(n+2) fibres. -/
theorem fibre₁_factsEv :
    ∀ᶠ m in atTop,
      Admissible (G.pair.fibre₁ D.N₁ D.P₁ D.k₁ m) ∧
      (∃ mF : ArithCoh.Theta.SymplecticMarking (G.pair.fibre₁ D.N₁ D.P₁ D.k₁ m).atlas
          (G.ι₁ ⊕ Unit), ArithCoh.Theta.GenusEqMarkingCard _ mF) ∧
      ArithCoh.Jorgenson.Gluing.FibreSpinNoHarmonic G.pair.B₁ (G.pair.τ m) G.pair.S₁
        G.pair.hcharts₁ G.pair.A₁ G.pair.Q₁ G.pair.e₁₁ G.pair.e₂₁ G.pair.he₁₁ G.pair.he₂₁ :=
  member_fibre_eventually_ev G.pair.B₁ G.pair.S₁ G.pair.hcharts₁ G.pair.A₁ G.pair.Q₁ G.pair.e₁₁
    G.pair.e₂₁ G.pair.he₁₁ G.pair.he₂₁ D.N₁ D.P₁ D.mB₁ D.k₁ G.pair.τ D.hτ₁ _ _
    (fay_fibre_eventually G.pair.B₁ G.pair.S₁ G.pair.hcharts₁ G.pair.A₁ G.pair.Q₁ G.pair.e₁₁
      G.pair.e₂₁ G.pair.he₁₁ G.pair.he₂₁ D.N₁ D.P₁ D.mB₁ hm₁ D.hΩ₁ hV₁ D.ε₁ D.hε₁ hS₁ _ _
      D.I₁ hmF₁ hVF₁)

include hm₀ hV₀ hS₀ hmF₀ hVF₀ in
/-- Eventual facts on the genus-(n+1) fibres. -/
theorem fibre₀_factsEv :
    ∀ᶠ m in atTop,
      Admissible (G.pair.fibre₀ D.N₀ D.P₀ D.k₀ m) ∧
      (∃ mF : ArithCoh.Theta.SymplecticMarking (G.pair.fibre₀ D.N₀ D.P₀ D.k₀ m).atlas
          (G.ι₀ ⊕ Unit), ArithCoh.Theta.GenusEqMarkingCard _ mF) ∧
      ArithCoh.Jorgenson.Gluing.FibreSpinNoHarmonic G.pair.B₀ (G.pair.τ m) G.pair.S₀
        G.pair.hcharts₀ G.pair.A₀ G.pair.Q₀ G.pair.e₁₀ G.pair.e₂₀ G.pair.he₁₀ G.pair.he₂₀ :=
  member_fibre_eventually_ev G.pair.B₀ G.pair.S₀ G.pair.hcharts₀ G.pair.A₀ G.pair.Q₀ G.pair.e₁₀
    G.pair.e₂₀ G.pair.he₁₀ G.pair.he₂₀ D.N₀ D.P₀ D.mB₀ D.k₀ G.pair.τ D.hτ₀ _ _
    (fay_fibre_eventually G.pair.B₀ G.pair.S₀ G.pair.hcharts₀ G.pair.A₀ G.pair.Q₀ G.pair.e₁₀
      G.pair.e₂₀ G.pair.he₁₀ G.pair.he₂₀ D.N₀ D.P₀ D.mB₀ hm₀ D.hΩ₀ hV₀ D.ε₀ D.hε₀ hS₀ _ _
      D.I₀ hmF₀ hVF₀)

include D in
/-- **`CharacteristicMatchingNS` is derived** from one fibre marking input (NS along the core
circle, the plumbed spin structure is `Q` on the exterior). -/
theorem charMatchingNSEv : G.pair.CharacteristicMatchingNS := by
  obtain ⟨m₁, I₁, hm₁⟩ := D.I₁.exists
  obtain ⟨m₀, I₀, hm₀⟩ := D.I₀.exists
  obtain ⟨a₁, b₁⟩ := fibreChar_matching G.pair.B₁ G.pair.S₁ G.pair.hcharts₁ G.pair.Q₁ G.pair.e₁₁
    G.pair.e₂₁ G.pair.he₁₁ G.pair.he₂₁ D.N₁ D.P₁ D.mB₁ I₁ D.ε₁ D.hε₁ _ _ D.hb₁ _ _ hm₁
  obtain ⟨a₀, b₀⟩ := fibreChar_matching G.pair.B₀ G.pair.S₀ G.pair.hcharts₀ G.pair.Q₀ G.pair.e₁₀
    G.pair.e₂₀ G.pair.he₁₀ G.pair.he₂₀ D.N₀ D.P₀ D.mB₀ I₀ D.ε₀ D.hε₀ _ _ D.hb₀ _ _ hm₀
  exact ⟨a₁, b₁, a₀, b₀⟩

include hm₁ hm₀ hV₁ hV₀ hS₁ hS₀ hmF₁ hmF₀ hVF₁ hVF₀ in
/-- **The spin ζ(0) bridge is derived** (h⁰(S) = 0 on the fibres and on the bases). -/
theorem spinShiftEv : G.pair.SpinZetaZeroShift :=
  G.pair.spinZetaZeroShift_of_noSpinZeroModes
    ⟨((fibre₁_factsEv G D hm₁ hV₁ hS₁ hmF₁ hVF₁).and
        (fibre₀_factsEv G D hm₀ hV₀ hS₀ hmF₀ hVF₀)).mono
        fun _ h => ⟨plumbingSpinZeroModes_eq_zero _ _ _ _ _ _ _ _ _ _ h.1.2.2,
          plumbingSpinZeroModes_eq_zero _ _ _ _ _ _ _ _ _ _ h.2.2.2⟩,
      baseSpinZeroModes_eq_zero _ _ _ _ hS₁, baseSpinZeroModes_eq_zero _ _ _ _ hS₀⟩

/-- **The concrete one-node pair**, with C3 *on this pair* (`hC3 : G.pair.C3`). -/
def thetaPairEv (hC3 : G.pair.C3) (hC4 : G.pair.C4) :
    GenusLawCurves.OneNodePair thetaGenus GeometricSurface.J (n + 2) (n + 1) :=
  PairOps.castGenus (by rw [G.card₁]) (by rw [G.card₀])
    (GeometricOneNodePair.toThetaOneNodePairChar G.pair D.N₁ D.P₁ D.k₁ D.N₀ D.P₀ D.k₀
      D.mB₁ hm₁ D.mB₀ hm₀
      ((fibre₁_factsEv G D hm₁ hV₁ hS₁ hmF₁ hVF₁).mono fun _ h => h.2.1)
      ((fibre₀_factsEv G D hm₀ hV₀ hS₀ hmF₀ hVF₀).mono fun _ h => h.2.1)
      D.hΩ₁ D.hΩ₀ hV₁ hV₀ D.ε₁ D.ε₀ D.hε₁ D.hε₀ D.hb₁ D.hb₀ hS₁ hS₀ D.hτ₁ D.hτ₀
      (charMatchingNSEv G D) hC3 hC4 G.pair.scalarZetaZeroShift
      (spinShiftEv G D hm₁ hm₀ hV₁ hV₀ hS₁ hS₀ hmF₁ hmF₀ hVF₁ hVF₀))

/-- **The concrete pair on admissible surfaces.** -/
def admPairEv (hC3 : G.pair.C3) (hC4 : G.pair.C4) :
    GenusLawCurves.OneNodePair admGenus admJ (n + 2) (n + 1) :=
  PairOps.restrict Admissible
    (thetaPairEv G D hm₁ hm₀ hV₁ hV₀ hS₁ hS₀ hmF₁ hmF₀ hVF₁ hVF₀ hC3 hC4)
    ((fibre₁_factsEv G D hm₁ hV₁ hS₁ hmF₁ hVF₁).mono fun _ h => h.1)
    ((fibre₀_factsEv G D hm₀ hV₀ hS₀ hmF₀ hVF₀).mono fun _ h => h.1)
    (baseSurface_admissible G.pair.S₁ G.pair.hcharts₁ G.pair.A₁ G.pair.Q₁ _ _ _ D.mB₁ hm₁ D.hΩ₁
      D.ε₁ D.hε₁ D.hb₁.1 D.hb₁.2 hS₁)
    (baseSurface_admissible G.pair.S₀ G.pair.hcharts₀ G.pair.A₀ G.pair.Q₀ _ _ _ D.mB₀ hm₀ D.hΩ₀
      D.ε₀ D.hε₀ D.hb₀.1 D.hb₀.2 hS₀)

/-- Sanity: the members of `admPairEv` are eventually the concrete plumbing fibres. -/
theorem admPairEv_F₁ (hC3 : G.pair.C3) (hC4 : G.pair.C4) :
    ∀ᶠ m in (atTop : Filter ℕ),
      ((admPairEv G D hm₁ hm₀ hV₁ hV₀ hS₁ hS₀ hmF₁ hmF₀ hVF₁ hVF₀ hC3 hC4).F₁ m).1 =
        G.pair.fibre₁ D.N₁ D.P₁ D.k₁ m :=
  PairOps.restrict_F₁ Admissible
    (thetaPairEv G D hm₁ hm₀ hV₁ hV₀ hS₁ hS₀ hmF₁ hmF₀ hVF₁ hVF₀ hC3 hC4) _ _ _ _

theorem admPairEv_F₀ (hC3 : G.pair.C3) (hC4 : G.pair.C4) :
    ∀ᶠ m in (atTop : Filter ℕ),
      ((admPairEv G D hm₁ hm₀ hV₁ hV₀ hS₁ hS₀ hmF₁ hmF₀ hVF₁ hVF₀ hC3 hC4).F₀ m).1 =
        G.pair.fibre₀ D.N₀ D.P₀ D.k₀ m :=
  PairOps.restrict_F₀ Admissible
    (thetaPairEv G D hm₁ hm₀ hV₁ hV₀ hS₁ hS₀ hmF₁ hmF₀ hVF₁ hVF₀ hC3 hC4) _ _ _ _

end Producer

/-! ## Assembly -/

section Assembly

variable (S : SupplyOfPairs) (F : FayBaseDataEv S) (T : CitedThetaEv S F)
  (Jo : CitedJoLuOnPairs S)

/-- The genus-1 class used for C1′: admissible genus-one models of genus 1. -/
def tateClassT (X : AdmSurf) : Prop := thetaGenus X.1 = 1 ∧ GenusOneModel X.1

/-- **C1′ on `tateClassT`, proved.** -/
theorem c1'_tateClassT : GenusLawCurves.C1' admGenus admJ tateClassT :=
  fun X hX => ⟨hX.1, hX.2.J_eq_zero X.2.2.1⟩

/-- The concrete pair of genera (n + 2, n + 1) of the supply, on admissible surfaces. -/
def supplyPairEv (hC4 : ∀ n, (S.geom n).pair.C4) (n : ℕ) :
    GenusLawCurves.OneNodePair admGenus admJ (n + 2) (n + 1) :=
  admPairEv (S.geom n) (F.fay n) (T.hm₁ n) (T.hm₀ n) (T.hV₁ n) (T.hV₀ n) (T.hS₁ n) (T.hS₀ n)
    (T.hmF₁ n) (T.hmF₀ n) (T.hVF₁ n) (T.hVF₀ n) (Jo.c3 n) (hC4 n)

theorem supplyPairEv_F₀ (hC4 : ∀ n, (S.geom n).pair.C4) (n : ℕ) :
    ∀ᶠ m in (atTop : Filter ℕ), ((supplyPairEv S F T Jo hC4 n).F₀ m).1 =
      (S.geom n).pair.fibre₀ (F.fay n).N₀ (F.fay n).P₀ (F.fay n).k₀ m :=
  admPairEv_F₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem supplyPairEv_F₁ (hC4 : ∀ n, (S.geom n).pair.C4) (n : ℕ) :
    ∀ᶠ m in (atTop : Filter ℕ), ((supplyPairEv S F T Jo hC4 n).F₁ m).1 =
      (S.geom n).pair.fibre₁ (F.fay n).N₁ (F.fay n).P₁ (F.fay n).k₁ m :=
  admPairEv_F₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem supplyPairEv_B₁ (hC4 : ∀ n, (S.geom n).pair.C4) (n : ℕ) :
    (supplyPairEv S F T Jo hC4 n).B₁.1 = (S.geom n).pair.base₁ (F.fay n).N₁ (F.fay n).P₁ := rfl

theorem supplyPairEv_B₀ (hC4 : ∀ n, (S.geom n).pair.C4) (n : ℕ) :
    (supplyPairEv S F T Jo hC4 n).B₀.1 = (S.geom n).pair.base₀ (F.fay n).N₀ (F.fay n).P₀ := rfl

/-- **The `PairSupply` of `GenusLawCurves`**, with the proved P¹ step and the on-targets
low-genus models. -/
def pairSupplyEv (L : LowGenusModelsOnTargets S F) (hC4 : ∀ n, (S.geom n).pair.C4) :
    GenusLawCurves.PairSupply admGenus admJ (p1Adm T.mP1 T.hmP1 T.p1_h0) tateClassT where
  pair := supplyPairEv S F T Jo hC4
  pair21_B₀ := P1ModelOnTargets.J_eq_of_admissible L.p1B₀ (supplyPairEv S F T Jo hC4 0).B₀.2
  pair21_B₁ := ⟨by
      have h := (supplyPairEv S F T Jo hC4 0).genus_B₁
      simp only [admGenus] at h
      omega, L.tate21B₁⟩
  pair21_F₀ := by
    have h1 := supplyPairEv_F₀ S F T Jo hC4 0
    have h2 := (supplyPairEv S F T Jo hC4 0).genus_F₀
    have h3 := L.tate21F₀
    refine (h1.and (h2.and h3)).mono fun m hm => ⟨hm.2.1, ?_⟩
    rw [hm.1]
    exact hm.2.2
  pair32_B₀ := ⟨by
      have h := (supplyPairEv S F T Jo hC4 1).genus_B₀
      simp only [admGenus] at h
      omega, L.tate32B₀⟩

end Assembly

/-! ## Milestone M0v2 -/

/-- **The class of surfaces covered by M0v2**: admissible surfaces of genus ≥ 2, admissible
genus-1 genus-one models (Tate models on targets or marked flat tori), and P¹ (round metric). -/
def M0ClassV2 (X : GeometricSurface) : Prop :=
  (Admissible X ∧ (2 ≤ thetaGenus X ∨ (thetaGenus X = 1 ∧ GenusOneModel X))) ∨
    X = p1Surface

/-- `M0ClassV2` contains `M0Class`. -/
theorem m0Class_toV2 {X : GeometricSurface} (h : M0Class X) : M0ClassV2 X := by
  rcases h with ⟨hA, h2 | ⟨h1, hT⟩⟩ | h
  · exact Or.inl ⟨hA, Or.inl h2⟩
  · exact Or.inl ⟨hA, Or.inr ⟨h1, Or.inl (tateModel_onTargets hT)⟩⟩
  · exact Or.inr h

/-- **Core of M0v2**, with C4 on every pair. -/
theorem m0v2_core (S : SupplyOfPairs) (F : FayBaseDataEv S) (L : LowGenusModelsOnTargets S F)
    (hD : CitedDeligne) (Jo : CitedJoLuOnPairs S) (T : CitedThetaEv S F)
    (hC4 : ∀ n, (S.geom n).pair.C4) (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 := by
  have hP1 : admGenus (p1Adm T.mP1 T.hmP1 T.p1_h0) = 0 := thetaGenus_p1Surface T.mP1 T.hmP1
  have key := GenusLawCurves.theorem_3_13_curves hP1 (c1_adm hD) (c2_adm hD) c1'_tateClassT
    (pairSupplyEv S F T Jo L hC4)
  have hJP1 : admJ (p1Adm T.mP1 T.hmP1 T.p1_h0) = a0 := p1Surface_J_eq_a0
  rcases hX with ⟨hA, hX⟩ | rfl
  · refine (key ⟨X, hA⟩ ?_).trans (by rw [hJP1])
    rcases hX with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact (key (p1Adm T.mP1 T.hmP1 T.p1_h0) (Or.inr (Or.inr rfl))).trans (by rw [hJP1]; rfl)

/-- **Milestone M0v2: Theorem 3.13 for Jorgenson's J on the concrete surfaces.**

For every `GeometricSurface` `X` in `M0ClassV2` (admissible of genus ≥ 2, an admissible genus-1
genus-one model — Tate model on targets or marked flat torus — or P¹),

  `X.J = (1 − thetaGenus X) · a(0)`,  `a(0) = jorgensonA0 ζ'(−1)`,

where `X.J = surfacePaperJ …` (rfl). Remaining inputs: the data `SupplyOfPairs`,
`FayBaseDataEv`, `LowGenusModelsOnTargets` (no witness in the repo yet), the cited `CitedDeligne`
(C1 cited; C2 flagged), `CitedJoLuOnPairs` (C3 on the supplied pairs, cited + compact-endpoint
extension), `CitedThetaEv` (C5), and the target `GluingC4` (C4). No P¹ normalization hypothesis
and no closure clause. -/
theorem jorgenson_theorem_3_13_M0v2 (S : SupplyOfPairs) (F : FayBaseDataEv S)
    (L : LowGenusModelsOnTargets S F) (hD : CitedDeligne) (Jo : CitedJoLuOnPairs S)
    (T : CitedThetaEv S F) (hC4 : GluingC4 S) (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  m0v2_core S F L hD Jo T hC4.c4 X hX

/-- **C4 from the double-difference gate** on every supplied pair, with eventual fibre markings:
the fibre h⁰ = 0 inputs of `Gluing.theorem312Compact_of_flatConvexCapDoubleDifference` come from
`fibre₁_factsEv` / `fibre₀_factsEv`. -/
theorem c4_of_gateEv (S : SupplyOfPairs) (F : FayBaseDataEv S) (T : CitedThetaEv S F)
    (hG : GluingGate S) (n : ℕ) : (S.geom n).pair.C4 :=
  ArithCoh.Jorgenson.Gluing.theorem312Compact_of_flatConvexCapDoubleDifference
    (S.geom n).pair.B₁ (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁
    (S.geom n).pair.B₀ (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀
    (S.geom n).pair.τ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
    (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀
    (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (S.geom n).pair.matched
    (hG.Lcap n)
    ((fibre₁_factsEv (S.geom n) (F.fay n) (T.hm₁ n) (T.hV₁ n) (T.hS₁ n) (T.hmF₁ n)
      (T.hVF₁ n)).mono fun _ h => h.2.2)
    ((fibre₀_factsEv (S.geom n) (F.fay n) (T.hm₀ n) (T.hV₀ n) (T.hS₀ n) (T.hmF₀ n)
      (T.hVF₀ n)).mono fun _ h => h.2.2)
    (T.hS₁ n) (T.hS₀ n) (hG.hdd n)

/-- **Milestone M0v2′**: M0v2 with C4 replaced by the gate's double-difference input `hdd`
(`GluingGate`). -/
theorem jorgenson_theorem_3_13_M0v2' (S : SupplyOfPairs) (F : FayBaseDataEv S)
    (L : LowGenusModelsOnTargets S F) (hD : CitedDeligne) (Jo : CitedJoLuOnPairs S)
    (T : CitedThetaEv S F) (hG : GluingGate S) (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  m0v2_core S F L hD Jo T (c4_of_gateEv S F T hG) X hX

/-! ## Sanity (anti-vacuity, review B1) -/

/-- The conclusion is about the concrete invariant. -/
theorem M0v2_J_eq_surfacePaperJ (X : GeometricSurface) :
    X.J = surfacePaperJ X.atlas X.spin X.metric X.period X.charα X.charβ := rfl

/-- On the fibres of the supplied pairs the invariant is `plumbingPaperJ` of the plumbing data. -/
theorem M0v2_fibre_J_eq_plumbingPaperJ (S : SupplyOfPairs) (F : FayBaseDataEv S) (n m : ℕ) :
    ((S.geom n).pair.fibre₁ (F.fay n).N₁ (F.fay n).P₁ (F.fay n).k₁ m).J =
      plumbingPaperJ (S.geom n).pair.B₁ ((S.geom n).pair.τ m) (S.geom n).pair.S₁
        (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁ (S.geom n).pair.he₁₁
        (S.geom n).pair.he₂₁ (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁
        ((F.fay n).N₁.bPeriodMatrix (F.fay n).P₁ (S.geom n).pair.hcharts₁
          (S.geom n).pair.hfirst₁ (S.geom n).pair.hsecond₁ (m + (F.fay n).k₁))
        (S.geom n).pair.fibreα₁ (S.geom n).pair.fibreβ₁ := rfl

/-- `p1Surface` is in the class, J(P¹) = a(0) unconditionally; the Tate fibres (also with the
metric changed off the targets) are Tate models on targets with J = 0. -/
theorem M0v2_sanity :
    M0ClassV2 p1Surface ∧ p1Surface.J = p1PaperJ ∧ p1Surface.J = a0 ∧
      ∀ (τ : Parameter) (A : AtlasMetric (baseMetricChart (X := ProjLine))) (r : ℝ),
        TateModelOnTargets (tateSurface τ A) ∧ (tateSurface τ A).J = 0 ∧
        (tateSurfaceWith τ (offTargetMetric (tateGrafted τ A) r) (tateOmega τ) (tateCharA τ)
          (tateCharB τ)).J = 0 :=
  ⟨Or.inr rfl, rfl, p1Surface_J_eq_a0, fun τ A r => ⟨tateModel_onTargets (tateModel_tateSurface τ A),
    tateSurface_J τ A, (tateModelOnTargets_offTarget τ A r).J_eq_zero⟩⟩

end ArithCoh.Jorgenson.ForwardJorgensonM0v2
