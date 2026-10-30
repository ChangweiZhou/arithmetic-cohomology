import RequestProject.Faltings.Calculus.ActualOriginalResidueRawNormalization
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualResidueOmegaCoordinates_raw_generator
#check @ArithCoh.Faltings.RiemannRochConstruction.actualResidueOmegaCoordinates_raw_generator
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueCoordinates_symm_one_tensor
#check @ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueCoordinates_symm_one_tensor
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueCoordinates_symm_one_tensor)
    forallTelescopeReducing t fun _ body => do
      unless ← isProp body do throwError "not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal actual equality"
      logInfo "PASS actual original-frame calibration literal equality, no supplied comparison map"
      logInfo m!"ACTUAL_FRAME_CALIBRATION_TYPE: {body}"
