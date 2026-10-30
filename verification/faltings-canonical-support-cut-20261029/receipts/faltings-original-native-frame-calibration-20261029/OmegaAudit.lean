import RequestProject.Faltings.Calculus.ActualOriginalOmegaFrameCoordinate
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaFrameCoordinate.actualOriginalOmegaRaw_rootFrame
#check @ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaFrameCoordinate.actualOriginalOmegaRaw_rootFrame
#print axioms ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaFrameCoordinate.actualOriginalOmegaCoordinate_rootFrame
#check @ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaFrameCoordinate.actualOriginalOmegaCoordinate_rootFrame
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalOmegaFrameCoordinate.actualOriginalOmegaCoordinate_rootFrame)
    forallTelescopeReducing t fun _ body => do
      unless ← isProp body do throwError "not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal actual equality"
      logInfo "PASS actual original-frame calibration literal equality, no supplied comparison map"
      logInfo m!"ACTUAL_FRAME_CALIBRATION_TYPE: {body}"
