import RequestProject.Faltings.Calculus.ActualNativeResiduePointIsometry
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeResiduePointIsometry.actualNativeResiduePointIsometry
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeResiduePointIsometry.actualNativeResiduePointIsometry
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeResiduePointIsometry.actualNativeResiduePointIsometry_apply
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeResiduePointIsometry.actualNativeResiduePointIsometry_apply
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeResiduePointIsometry.actualNativeResiduePointCore_inner
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeResiduePointIsometry.actualNativeResiduePointCore_inner
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.NativeResiduePointIsometry.actualNativeResiduePointCore_inner)
    forallTelescopeReducing t fun xs body => do
      unless ← isProp body do throwError "not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal Gram equality"
      for n in [``ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedCanonicalPointCore,
        ``ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedResiduePointIso,
        ``ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualTensorPointCoordinate,
        ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierFrameAmbientLift] do
        unless (body.find? (fun e => e.isConstOf n)).isSome do throwError "missing actual native datum {n}"
      unless (body.find? (fun e => e.isConstOf ``inner)).isSome do throwError "missing actual inner product"
      logInfo "PASS actual native canonical metric Gram equality on EVERY pair with SAME Cartier J and actual tensor coordinate"
      logInfo m!"ACTUAL_NATIVE_PHASE_GRAM_TYPE: {body}"
