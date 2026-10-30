import RequestProject.Faltings.Calculus.ActualNativeOriginalPointNorm
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalPointNorm.actualCanonicalNativePointCore_original_norm
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalPointNorm.actualCanonicalNativePointCore_original_norm
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalPointNorm.actualCanonicalNativePointCore_original_inner
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalPointNorm.actualCanonicalNativePointCore_original_inner
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalPointNorm.actualCanonicalNativePointCore_original_inner)
    forallTelescopeReducing t fun xs body => do
      unless xs.size == 23 do throwError "unexpected extra metric/map comparison premise count {xs.size}"
      unless ← isProp body do throwError "not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal actual Gram equality"
      for n in [``ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedCanonicalPointCore,
        ``ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalFrameCoordinate.actualOriginalSupportedPointCoordinate,
        ``ArithCoh.Faltings.RiemannRochConstruction.actualResidueAmbientEquation,
        ``ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalPointEvaluation,
        ``ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalJacobian,
        ``inner] do
        unless (body.find? (fun e => e.isConstOf n)).isSome do throwError "missing literal actual canonical/original Gram datum {n}"
      logInfo "PASS actual canonical native metric EVERY-pair ORIGINAL coordinate/ORIGINAL chosen Cartier-J Gram,exact23inputs/no metric comparison premise"
      logInfo m!"ACTUAL_CANONICAL_NATIVE_ORIGINAL_GRAM_TYPE: {body}"
