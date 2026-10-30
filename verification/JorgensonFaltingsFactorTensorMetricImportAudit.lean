import RequestProject.Faltings.Calculus.ActualCartierFactorTensorPointMetric
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualTensorPointCoordinate
#check @ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualTensorPointCoordinate
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualFactorTensorPointCore
#check @ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualFactorTensorPointCore
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualFactorTensorPointCore_norm
#check @ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualFactorTensorPointCore_norm

open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let m := `RequestProject.Faltings.Calculus.ActualCartierFactorTensorPointMetric
    let weight := Lean.mkPrivateNameCore m
      `ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualFactorUnitWeight
    let c ← getConstInfo ``ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualFactorTensorPointCore
    unless (c.value?.get!.find? (fun e => e.isConstOf weight)).isSome do
      throwError "actual tensor core did not use independent factor norm weight"
    let w ← getConstInfo weight
    for n in [Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaCartierCanonicalPointNorm
        `ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.omegaPointCore,
        ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCore,
        ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointUnit] do
      unless (w.value?.get!.find? (fun e => e.isConstOf n)).isSome do
        throwError "factor weight not computed from actual independent factor datum {n}"
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualFactorTensorPointCore_norm)
    forallTelescopeReducing t fun _ body => do
      unless ← isProp body do throwError "whole tensor core norm not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal actual norm equality"
      for n in [``ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualFactorTensorPointCore,
          ``ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualTensorPointCoordinate,
          ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierFrameAmbientLift] do
        unless (body.find? (fun e => e.isConstOf n)).isSome do
          throwError "missing actual whole tensor point norm datum {n}"
      logInfo "PASS actual Npoint core defined by independent factor norms;whole actual coefficient/J Green norm equality"
      logInfo m!"LITERAL_WHOLE_NPOINT_NORM: {body}"
