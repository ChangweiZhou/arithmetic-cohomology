import RequestProject.Faltings.Calculus.ActualNativeOriginalFrameCoordinate
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalFrameCoordinate.actualOriginalSupportedPointCoordinate
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalFrameCoordinate.actualOriginalSupportedPointCoordinate
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalFrameCoordinate.actualNativeOriginalPointCoordinate_eq
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalFrameCoordinate.actualNativeOriginalPointCoordinate_eq
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalFrameCoordinate.actualNativeOriginalPointCoordinate_eq)
    forallTelescopeReducing t fun xs body => do
      unless xs.size == 15 do throwError "unexpected extra comparison premise count {xs.size}"
      unless ← isProp body do throwError "not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal WHOLE native coordinate equality"
      for n in [``ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedResiduePointIso,
        ``ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualTensorPointCoordinate,
        ``ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalFrameCoordinate.actualOriginalSupportedPointCoordinate] do
        unless (body.find? (fun e => e.isConstOf n)).isSome do throwError "missing literal actual native map/frame {n}"
      logInfo "PASS WHOLE actual native canonical/original residue coordinate equality,exact15inputs,no comparison premise"
      logInfo m!"ACTUAL_NATIVE_ORIGINAL_COORDINATE_TYPE: {body}"
    let d ← getConstInfo ``ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalFrameCoordinate.actualOriginalSupportedPointCoordinate
    let some value := d.value? | throwError "missing original coordinate constructor"
    for n in [``ArithCoh.RelativeCanonical.geometricComplexPointFibreCoordinates,
      ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueRestrictionFrame] do
      unless (value.find? (fun e => e.isConstOf n)).isSome do throwError "original native frame constructor replaced {n}"
    logInfo "PASS literal original geometric point coordinate/original residue restriction-frame constructor"
