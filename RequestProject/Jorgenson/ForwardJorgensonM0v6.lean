module

public import RequestProject.Jorgenson.Degeneration.TowerLowGenusAssembly

/-!
# Milestone M0v6: Theorem 3.13 with the route-D tower and the low-genus input proved

`jorgenson_theorem_3_13_M0v5` took, besides the radial coupling residual `hL` and the cited inputs,
two low-genus clauses for the route-D supply `towerSupply3 hL`:

* `hF₀` (genus-1 fibres of pair 0, with the θ-norm clause): **proved**
  (`TowerLowGenus.towerSupply3_hF₀`): the Fay B-period of the plumbed P¹ is exactly
  `τ′ = (Log τ − log 4)/2πi` (`PairZero.pairZeroN₀_bPeriod_inr`), the Tate characteristic is
  `(0, 0)` (`tateDelta_eq_true`), so the θ-norm is the Tate θ-norm;
* `h32` (genus-1 base of pair 1, a `GenusOneModel`): **false as stated through `FlatTorusModel`**
  (`TowerLowGenus.not_flatTorusModel_towerPairOne_base₀`: the base lives on the 8-chart atlas
  `torusAtlasR 3 _ 1`, `FlatTorusModel` fixes the 6-chart `torusBaseAtlas`), and *not provable*
  through `TateModelOnTargets` (carrier `FlatTorus` vs. `Fiber tateBase τ`). It is a
  `TorusRModel` (`TowerLowGenus.towerPairOne_base₀_torusRModel`) on which J = 0 is proved by atlas
  and metric independence (`TowerLowGenus.TorusRModel.J_eq_zero`); the assembly is redone with
  the widened genus-1 class `tateClassR` (`TowerLowGenus.jorgenson_theorem_3_13_M0v4R`).

* **`jorgenson_theorem_3_13_M0v6`**: from `hL`, `hD`, `Jo`, `T`, `hG` only;
* `jorgenson_theorem_3_13_M0v6_of_liftBilinearMarked`: the same from `LiftBilinearMarked`.
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.ForwardJorgensonM0v6

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v3 ArithCoh.Jorgenson.ForwardJorgensonM0v4
open ArithCoh.Jorgenson.Degeneration.TowerFay2 ArithCoh.Jorgenson.Degeneration.TowerFayFinal
open ArithCoh.Jorgenson.Degeneration.TowerLowGenus

/-- **Milestone M0v6: Theorem 3.13 for Jorgenson's J, route-D tower, low-genus input proved.**
For every `GeometricSurface` `X` in `M0ClassV2`, `X.J = (1 − thetaGenus X) · a(0)`, from the
radial coupling residual `hL` and the cited inputs `hD` (Deligne), `Jo` (C3), `T` (C5), `hG`
(matched gate) for the supply `towerSupply3 hL`. -/
theorem jorgenson_theorem_3_13_M0v6 (hL : LiftBilinearMarkedR)
    (hD : CitedDeligne) (Jo : CitedJoLuOnPairs (towerSupply3 hL))
    (T : CitedThetaEvV3 (towerSupply3 hL) (towerFayBaseDataEv3 hL))
    (hG : GluingGateMatched (towerSupply3 hL)) (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v4R (towerSupply3 hL) (towerFayBaseDataEv3 hL)
    (lowGenusModelsR_tower3 hL) hD Jo T hG X hX

/-- **M0v6 from `LiftBilinearMarked`** (the unrestricted coupling residual). -/
theorem jorgenson_theorem_3_13_M0v6_of_liftBilinearMarked (hB : LiftBilinearMarked)
    (hD : CitedDeligne) (Jo : CitedJoLuOnPairs (towerSupply3 (liftBilinearMarkedR_of hB)))
    (T : CitedThetaEvV3 (towerSupply3 (liftBilinearMarkedR_of hB))
      (towerFayBaseDataEv3 (liftBilinearMarkedR_of hB)))
    (hG : GluingGateMatched (towerSupply3 (liftBilinearMarkedR_of hB))) (X : GeometricSurface)
    (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  jorgenson_theorem_3_13_M0v6 (liftBilinearMarkedR_of hB) hD Jo T hG X hX

end ArithCoh.Jorgenson.ForwardJorgensonM0v6
