module

public import RequestProject.Jorgenson.ForwardJorgensonM0v3
public import RequestProject.Jorgenson.Gluing.GateMatchedFibre

/-!
# Milestone M0v4: Theorem 3.13 with the matched capped-base gate

T5 found (`ROADMAP.md`, "T5 finding: capped-base metric mismatch") that the capped base of the
gate `GluingGate` (`cappedBaseSpinLogDet'`, cutoff `outerCut`) is **not** isometric to the
flat-neck fibre on the exterior `X°` of the cut circle (the fibre glues with
`endCutoff (log |z|)`), so the Dirichlet terms of `hδ` would not cancel. The repair rebuilds the
capped base from `matchedCappedDensity` (`Gluing/GateMatched*`):

* `GluingGateMatched S`: as `GluingGate S`, with `matchedCappedBaseSpinLogDet` in the double
  difference.
* `c4_of_gateMatched` (M0 route, `FayBaseData`/`CitedTheta`) and `c4_of_gateMatchedEv` (M0v2/M0v3
  route, `FayBaseDataEv`/`CitedThetaEv`): C4 on every supplied pair from the matched gate.
* `jorgenson_theorem_3_13_M0'_matched`, `jorgenson_theorem_3_13_M0v2'_matched` and
  **`jorgenson_theorem_3_13_M0v4`** (= `jorgenson_theorem_3_13_M0v3'` with `GluingGateMatched`).
* `gluingPair_exterior_iso₁ / ₀`: on every supplied pair and every member, the flat-neck fibre and
  the matched capped base metrics agree on `X°` (both ends), the input of T5's `Iso`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v4

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v3
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking

/-- **`GluingGateMatched`** (C4 replaced by the double-difference input of the **matched**
convex-cap gate): for every supplied pair, cap lengths `Lcap n` and the limit `hdd` of the
flat-neck fibre spin log-determinants minus the matched capped-base spin log-determinants
(`matchedCappedBaseSpinLogDet`, whose metric agrees with the fibre on `X°`). -/
structure GluingGateMatched (S : SupplyOfPairs) where
  Lcap : ℕ → ℕ → ℝ
  hdd : ∀ n, Tendsto (fun m =>
      ArithCoh.Jorgenson.Gluing.flatFibreSpinLogDet (S.geom n).pair.B₁ ((S.geom n).pair.τ m)
          (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.Q₁
          (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁ (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ -
        ArithCoh.Jorgenson.Gluing.flatFibreSpinLogDet (S.geom n).pair.B₀ ((S.geom n).pair.τ m)
          (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.Q₀
          (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ -
        (ArithCoh.Jorgenson.Gluing.matchedCappedBaseSpinLogDet (S.geom n).pair.B₁
            (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.e₁₁
            (S.geom n).pair.e₂₁ (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.Q₁
            (Lcap n m) -
          ArithCoh.Jorgenson.Gluing.matchedCappedBaseSpinLogDet (S.geom n).pair.B₀
            (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.e₁₀
            (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (S.geom n).pair.Q₀
            (Lcap n m)))
    atTop (𝓝 0)

/-! ## C4 from the matched gate -/

/-- **C4 from the matched gate** on every supplied pair (M0 route: fibre markings for all `m`). -/
theorem c4_of_gateMatched (S : SupplyOfPairs) (F : FayBaseData S) (T : CitedTheta S F)
    (hG : GluingGateMatched S) (n : ℕ) : (S.geom n).pair.C4 :=
  ArithCoh.Jorgenson.Gluing.theorem312Compact_of_flatMatchedCapDoubleDifference_fibreMarking
    (S.geom n).pair.B₁ (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁
    (S.geom n).pair.B₀ (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀
    (S.geom n).pair.τ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
    (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀
    (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀
    (F.fay n).N₁ (F.fay n).P₁ (F.fay n).k₁ (F.fay n).N₀ (F.fay n).P₀ (F.fay n).k₀
    (F.fay n).mB₁ (F.fay n).mB₀ (S.geom n).pair.matched (hG.Lcap n)
    (F.fay n).hτ₁ (F.fay n).hτ₀ (T.hm₁ n) (T.hm₀ n) (F.fay n).hΩ₁ (F.fay n).hΩ₀
    (T.hV₁ n) (T.hV₀ n) (F.fay n).ε₁ (F.fay n).ε₀ (F.fay n).hε₁ (F.fay n).hε₀
    (F.fay n).I₁ (F.fay n).I₀ (T.hVF₁ n) (T.hVF₀ n) (T.hS₁ n) (T.hS₀ n) (hG.hdd n)

/-- **C4 from the matched gate** on every supplied pair, with eventual fibre markings (M0v2 /
M0v3 route): the fibre h⁰ = 0 inputs come from `fibre₁_factsEv` / `fibre₀_factsEv`. -/
theorem c4_of_gateMatchedEv (S : SupplyOfPairs) (F : FayBaseDataEv S) (T : CitedThetaEv S F)
    (hG : GluingGateMatched S) (n : ℕ) : (S.geom n).pair.C4 :=
  ArithCoh.Jorgenson.Gluing.theorem312Compact_of_flatMatchedCapDoubleDifference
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

/-! ## The milestones with the matched gate -/

/-- **Milestone M0′, matched gate**: M0 with C4 replaced by the matched gate input. -/
theorem jorgenson_theorem_3_13_M0'_matched (S : SupplyOfPairs) (F : FayBaseData S)
    (L : LowGenusModels S F) (hD : CitedDeligne) (Jo : CitedJoLu) (T : CitedTheta S F)
    (hN : P1Normalization) (hG : GluingGateMatched S) (X : GeometricSurface) (hX : M0Class X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  m0_core S F L hD Jo T hN (c4_of_gateMatched S F T hG) X hX

/-- **Milestone M0v2′, matched gate**: M0v2 with C4 replaced by the matched gate input. -/
theorem jorgenson_theorem_3_13_M0v2'_matched (S : SupplyOfPairs) (F : FayBaseDataEv S)
    (L : LowGenusModelsOnTargets S F) (hD : CitedDeligne) (Jo : CitedJoLuOnPairs S)
    (T : CitedThetaEv S F) (hG : GluingGateMatched S) (X : GeometricSurface)
    (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  m0v2_core S F L hD Jo T (c4_of_gateMatchedEv S F T hG) X hX

/-- **Milestone M0v4: Theorem 3.13 for Jorgenson's J on the concrete surfaces, matched gate.**

For every `GeometricSurface` `X` in `M0ClassV2`,

  `X.J = (1 − thetaGenus X) · a(0)`,

with the inputs of `jorgenson_theorem_3_13_M0v3'` (C5 reduced by Riemann's theorem,
`CitedThetaEvV3`), except that the gate is `GluingGateMatched`: the capped bases are built from
`matchedCappedDensity`, whose metric agrees with the flat-neck fibre on `X°`
(`gluingPair_exterior_iso₁`, `gluingPair_exterior_iso₀`). -/
theorem jorgenson_theorem_3_13_M0v4 (S : SupplyOfPairs) (F : FayBaseDataEv S)
    (L : LowGenusModelsOnTargets S F) (hD : CitedDeligne) (Jo : CitedJoLuOnPairs S)
    (T : CitedThetaEvV3 S F) (hG : GluingGateMatched S) (X : GeometricSurface)
    (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v2'_matched S F L hD Jo T.toCitedThetaEv hG X hX

/-! ## `X°` agreement on the supplied pairs (for T5's `Iso`) -/

/-- **`X°` agreement on the genus-(n+2) side of every supplied pair**, for every member `m` and
cap length `L`: on `max(4|τ_m|, √2 capRadius L) ≤ |z| < 1` the flat-neck fibre metric (neck
chart) equals the matched capped base metric (first marked chart), and at the second end the
pull-back by `w ↦ τ_m/w` equals it in the second marked chart. -/
theorem gluingPair_exterior_iso₁ (S : SupplyOfPairs) (n m : ℕ) (L : ℝ) :
    (∀ z : ℂ, 4 * ‖((S.geom n).pair.τ m).value‖ ≤ ‖z‖ →
      2 * ArithCoh.Jorgenson.Gluing.capRadius L ^ 2 ≤ ‖z‖ ^ 2 → ‖z‖ < 1 →
      (ArithCoh.Jorgenson.Gluing.flatFibreMetric (S.geom n).pair.B₁ ((S.geom n).pair.τ m)
          (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.e₁₁
          (S.geom n).pair.e₂₁ (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁).weight (Sum.inr ()) z =
        (ArithCoh.Jorgenson.Gluing.matchedCappedBaseMetric (S.geom n).pair.B₁ (S.geom n).pair.S₁
          (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
          (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ L).weight (S.geom n).pair.e₁₁ z) ∧
    (∀ w : ℂ, 4 * ‖((S.geom n).pair.τ m).value‖ ≤ ‖w‖ →
      2 * ArithCoh.Jorgenson.Gluing.capRadius L ^ 2 ≤ ‖w‖ ^ 2 → ‖w‖ < 1 →
      (ArithCoh.Jorgenson.Gluing.flatFibreMetric (S.geom n).pair.B₁ ((S.geom n).pair.τ m)
          (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.e₁₁
          (S.geom n).pair.e₂₁ (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁).weight (Sum.inr ())
          (neckSwap ((S.geom n).pair.τ m) w) * swapJacobian ((S.geom n).pair.τ m) w =
        (ArithCoh.Jorgenson.Gluing.matchedCappedBaseMetric (S.geom n).pair.B₁ (S.geom n).pair.S₁
          (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
          (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ L).weight (S.geom n).pair.e₂₁ w) :=
  ArithCoh.Jorgenson.Gluing.flatFibreMetric_eq_matchedCappedBaseMetric_on_exterior _ _ _ _ _ _ _
    _ _ L

/-- **`X°` agreement on the genus-(n+1) side of every supplied pair** (as
`gluingPair_exterior_iso₁`). -/
theorem gluingPair_exterior_iso₀ (S : SupplyOfPairs) (n m : ℕ) (L : ℝ) :
    (∀ z : ℂ, 4 * ‖((S.geom n).pair.τ m).value‖ ≤ ‖z‖ →
      2 * ArithCoh.Jorgenson.Gluing.capRadius L ^ 2 ≤ ‖z‖ ^ 2 → ‖z‖ < 1 →
      (ArithCoh.Jorgenson.Gluing.flatFibreMetric (S.geom n).pair.B₀ ((S.geom n).pair.τ m)
          (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.e₁₀
          (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀).weight (Sum.inr ()) z =
        (ArithCoh.Jorgenson.Gluing.matchedCappedBaseMetric (S.geom n).pair.B₀ (S.geom n).pair.S₀
          (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀
          (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ L).weight (S.geom n).pair.e₁₀ z) ∧
    (∀ w : ℂ, 4 * ‖((S.geom n).pair.τ m).value‖ ≤ ‖w‖ →
      2 * ArithCoh.Jorgenson.Gluing.capRadius L ^ 2 ≤ ‖w‖ ^ 2 → ‖w‖ < 1 →
      (ArithCoh.Jorgenson.Gluing.flatFibreMetric (S.geom n).pair.B₀ ((S.geom n).pair.τ m)
          (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.e₁₀
          (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀).weight (Sum.inr ())
          (neckSwap ((S.geom n).pair.τ m) w) * swapJacobian ((S.geom n).pair.τ m) w =
        (ArithCoh.Jorgenson.Gluing.matchedCappedBaseMetric (S.geom n).pair.B₀ (S.geom n).pair.S₀
          (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀
          (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ L).weight (S.geom n).pair.e₂₀ w) :=
  ArithCoh.Jorgenson.Gluing.flatFibreMetric_eq_matchedCappedBaseMetric_on_exterior _ _ _ _ _ _ _
    _ _ L

end ArithCoh.Jorgenson.ForwardJorgensonM0v4
