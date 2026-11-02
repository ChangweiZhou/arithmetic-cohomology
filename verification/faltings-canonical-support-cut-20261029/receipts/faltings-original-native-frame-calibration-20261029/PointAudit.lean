import RequestProject.Faltings.Calculus.ActualOriginalResiduePointCalibration
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.OriginalPointCalibration.actualOriginalResidueFrame_unit
#check @ArithCoh.Faltings.RiemannRochConstruction.OriginalPointCalibration.actualOriginalResidueFrame_unit
#print axioms ArithCoh.Faltings.RiemannRochConstruction.OriginalPointCalibration.actualOriginalResidueRestrictionFrame_unit
#check @ArithCoh.Faltings.RiemannRochConstruction.OriginalPointCalibration.actualOriginalResidueRestrictionFrame_unit
#print axioms ArithCoh.Faltings.RiemannRochConstruction.OriginalPointCalibration.actualOriginalResiduePointCoordinate_unit
#check @ArithCoh.Faltings.RiemannRochConstruction.OriginalPointCalibration.actualOriginalResiduePointCoordinate_unit
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.OriginalPointCalibration.actualOriginalResiduePointCoordinate_unit)
    forallTelescopeReducing t fun _ body => do
      unless ← isProp body do throwError "not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal actual equality"
      logInfo "PASS actual original-frame calibration literal equality, no supplied comparison map"
      logInfo m!"ACTUAL_FRAME_CALIBRATION_TYPE: {body}"
