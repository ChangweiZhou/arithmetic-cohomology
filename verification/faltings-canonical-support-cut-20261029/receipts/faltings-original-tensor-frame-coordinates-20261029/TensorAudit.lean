import RequestProject.Faltings.Calculus.ActualOriginalTensorFrameCoordinate
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.OriginalTensorFrameCoordinate.actualRootResidueTensorFrame
#check @ArithCoh.Faltings.RiemannRochConstruction.OriginalTensorFrameCoordinate.actualRootResidueTensorFrame
#print axioms ArithCoh.Faltings.RiemannRochConstruction.OriginalTensorFrameCoordinate.actualOriginalTensorCoordinate_rootFrame
#check @ArithCoh.Faltings.RiemannRochConstruction.OriginalTensorFrameCoordinate.actualOriginalTensorCoordinate_rootFrame
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels ``ArithCoh.Faltings.RiemannRochConstruction.OriginalTensorFrameCoordinate.actualOriginalTensorCoordinate_rootFrame)
    forallTelescopeReducing t fun xs body => do
      unless xs.size == 9 do throwError "unexpected input/comparison premise count {xs.size}"
      unless ← isProp body do throwError "not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal whole coordinate equality"
      for n in [``ArithCoh.Faltings.RiemannRochConstruction.OriginalTensorFrameCoordinate.actualRootResidueTensorFrame,
        ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueCoordinates] do
        unless (body.find? (fun e => e.isConstOf n)).isSome do throwError "missing literal original/root frame {n}"
      logInfo "PASS WHOLE original/root frame coordinate equality on EVERY section,exact9inputs/no comparison premise"
      logInfo m!"ACTUAL_WHOLE_FRAME_COORDINATE_TYPE: {body}"
