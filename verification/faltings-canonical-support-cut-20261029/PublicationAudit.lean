import RequestProject.Faltings.Calculus.ActualHorizontalSupportCanonicalMetric
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric.actualHorizontalResidueCanonicalLift_source_square
#check @ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric.actualHorizontalResidueCanonicalLift_source_square
#print axioms ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric.actualHorizontalCanonical_original_named_coordinate
#check @ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric.actualHorizontalCanonical_original_named_coordinate
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalPointNorm.actualCanonicalNativePointCore_original_inner
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalPointNorm.actualCanonicalNativePointCore_original_inner
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric.actualHorizontalResidueCanonicalLift_source_square)
    forallTelescopeReducing t fun xs body => do
      unless xs.size == 12 do throwError "Unexpected support comparison premise"
      unless ← isProp body do throwError "Not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "Not literal source-square equality"
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalPointNorm.actualCanonicalNativePointCore_original_inner)
    forallTelescopeReducing t fun xs body => do
      unless xs.size == 23 do throwError "Unexpected metric comparison premise"
      unless ← isProp body do throwError "Not Prop"
      for n in [``ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedCanonicalPointCore,
        ``ArithCoh.Faltings.RiemannRochConstruction.NativeOriginalFrameCoordinate.actualOriginalSupportedPointCoordinate,
        ``ArithCoh.Faltings.RiemannRochConstruction.actualResidueAmbientEquation] do
        unless (body.find? (fun e => e.isConstOf n)).isSome do throwError "Actual map/metric datum replaced {n}"
    logInfo "PASS standalone actual support/canonical-coordinate importing cut;Green parameter specialization/intrinsic metric/Haar chi/terminal RR NOT claimed"
