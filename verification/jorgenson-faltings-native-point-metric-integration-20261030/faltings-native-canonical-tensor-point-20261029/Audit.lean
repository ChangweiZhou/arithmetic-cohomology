import RequestProject.Faltings.Calculus.ActualNativeCartierTensorPointMetric
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedResiduePointIso
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedResiduePointIso
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedResiduePointIso_section
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedResiduePointIso_section
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedCanonicalPointCore
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedCanonicalPointCore
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedResiduePointIso_inner
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedResiduePointIso_inner
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedResiduePointIso_norm
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedResiduePointIso_norm
#print axioms ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedCanonicalPointCore_norm
#check @ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedCanonicalPointCore_norm

open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedCanonicalPointCore_norm)
    forallTelescopeReducing t fun _ body => do
      unless ← isProp body do throwError "native metric receiver not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal whole native point norm equality"
      for n in [``ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedCanonicalPointCore,
          ``ArithCoh.Faltings.RiemannRochConstruction.NativeCanonicalTensorPoint.actualSupportedResiduePointIso,
          ``ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualTensorPointCoordinate,
          ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierFrameAmbientLift] do
        unless (body.find? (fun e => e.isConstOf n)).isSome do
          throwError "missing actual native metric/map datum {n}"
      logInfo "PASS true original E-then-point N carrier + actual canonical point iso + whole coefficient/J tensor norm"
      logInfo m!"LITERAL_NATIVE_CANONICAL_POINT_NORM: {body}"
