import FaltingsRRActualGlobalOmegaFrameNormalization
#print axioms ArithCoh.Jorgenson.DeligneDualLine.tensorFrame
#print axioms ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjFrame
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGlobalOmegaFrame.actualOriginalRawCertificate
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGlobalOmegaFrame.actualOriginalOmegaRaw_rootFrame
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeGlobalOmegaFrame.actualOriginalOmegaCoordinate_rootFrame
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeGlobalOmegaFrame.actualOriginalOmegaCoordinate_rootFrame
run_elab do
  let ci ← Lean.getConstInfo ``ArithCoh.Faltings.RiemannRochConstruction.NativeGlobalOmegaFrame.actualOriginalRawCertificate
  Lean.Meta.forallTelescopeReducing ci.type fun xs body => do
    unless ← Lean.Meta.isProp body do throwError "Expected actual normalization Prop"
    unless xs.size == 8 do throwError "Unexpected extra actual normalization premise"
    unless body.getAppFn.isConstOf ``ArithCoh.Faltings.RiemannRochConstruction.NativeGlobalOmegaFrame.rawStatement do throwError "Unexpected predicate"
    let args := body.getAppArgs
    unless args.size == 8 do throwError "Unexpected predicate arity"
    unless args[4]!.getAppFn.isConstOf ``ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjFrame do
      throwError "Original global-e raw frame replaced"
    unless args[7]!.getAppFn.isConstOf ``ArithCoh.Faltings.RiemannRochConstruction.actualResidueOmegaRawGenerator do
      throwError "Original residue raw generator replaced"
    Lean.logInfo "PASS exact8actual parameters/literal SAME omegaAdjFrame/original residue raw generator/no comparison premise"
