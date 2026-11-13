import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackStageUnits
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackCompositeApp

/-! Unit normalization through explicitly specialized component equations.
All component maps and unit witnesses retain their checked canonical definitions. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange
universe u
open AffineOpenPullbackStages
set_option stderrAsMessages false

theorem affineOpenPullbackStages_unit {X Y : Scheme.{u}}
    (f : X ⟶ Y) (N : Y.Modules) (U : Y.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) (s : Γ(N, U)) :
    (composite f N U hU hV (affineOpenPullback_square f U hU hV)).hom.app ⊤
      ((restrictToPullback f N U hU hV).inv.app ⊤ (localUnit f N U hU hV s)) =
    targetUnit f N U hU hV s := by
  run_tac do
    let stderr ← IO.getStderr
    stderr.putStr "STRUCTURAL CHAIN phase 0: theorem entry\n"
    stderr.flush
  have h0 := iso_inv_hom_app (restrictToPullback f N U hU hV) ⊤
    (localUnit f N U hU hV s)
  have h1 := composePullback_unit f N U hU hV s
  have h2 := squarePullback_unit f N U hU hV s
  have h3 := decomposePullback_unit f N U hU hV s
  have h4 := pullbackToRestrict_unit f N U hU hV s
  run_tac do
    let stderr ← IO.getStderr
    stderr.putStr "STRUCTURAL CHAIN phase 1: all component laws specialized\n"
    stderr.flush
  have h01 := congrArg
    (fun t : Γ(localPullback f N U hU hV, ⊤) =>
      (pullbackToRestrict f N U hU hV).hom.app ⊤
        ((decomposePullback f N U hU hV).hom.app ⊤
          ((squarePullback f N U hU hV (affineOpenPullback_square f U hU hV)).hom.app ⊤
            ((composePullback f N U hU hV).hom.app ⊤ t)))) h0
  have h12 := congrArg
    (fun t : Γ(compositePullback f N U hU hV, ⊤) =>
      (pullbackToRestrict f N U hU hV).hom.app ⊤
        ((decomposePullback f N U hU hV).hom.app ⊤
          ((squarePullback f N U hU hV (affineOpenPullback_square f U hU hV)).hom.app ⊤ t))) h1
  have h23 := congrArg
    (fun t : Γ(affineCompositePullback f N U hU hV, ⊤) =>
      (pullbackToRestrict f N U hU hV).hom.app ⊤
        ((decomposePullback f N U hU hV).hom.app ⊤ t)) h2
  have h34 := congrArg
    (fun t : Γ(affineIteratedPullback f N U hU hV, ⊤) =>
      (pullbackToRestrict f N U hU hV).hom.app ⊤ t) h3
  run_tac do
    let stderr ← IO.getStderr
    stderr.putStr "STRUCTURAL CHAIN phase 2: fixed-map congruences constructed\n"
    stderr.flush
  have hc := composite_hom_app_apply f N U hU hV
    (affineOpenPullback_square f U hU hV) ⊤
    ((restrictToPullback f N U hU hV).inv.app ⊤ (localUnit f N U hU hV s))
  exact hc.trans (h01.trans (h12.trans (h23.trans (h34.trans h4))))

#eval show IO Unit from do
  let stderr ← IO.getStderr
  stderr.putStr "STRUCTURAL CHAIN phase 3: declaration accepted\n"
  stderr.flush
end ArithCoh.Archimedean.H1BaseChange
