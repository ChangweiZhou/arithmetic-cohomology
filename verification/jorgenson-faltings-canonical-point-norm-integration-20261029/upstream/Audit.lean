import RequestProject.Faltings.Calculus.ActualOmegaCartierCanonicalPointNorm
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierFrameEquation
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierFrameEquation
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierFrameAmbientLift
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierFrameAmbientLift
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierFrameAmbientLift_lifts
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierFrameAmbientLift_lifts
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierOmegaCanonicalPointNorm
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierOmegaCanonicalPointNorm

open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierOmegaCanonicalPointNorm)
    forallTelescopeReducing t fun _ ty => do
      unless ← isProp ty do throwError "actual Cartier tensor norm not Prop"
      unless (ty.find? (fun e => e.isConstOf
        ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierFrameAmbientLift)).isSome do
        throwError "SAME actual original Cartier frame lift was replaced by free r"
      let ex ← withTransparency .all (whnf ty)
      unless ex.getAppFn.isConstOf ``Eq do throwError "not literal actual two-factor norm equality"
      for n in [``ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso,
          ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointCore,
          ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalCartierTensor.canonicalInversePointUnit] do
        unless (ex.find? (fun e => e.isConstOf n)).isSome do
          throwError "missing SAME actual tensor norm datum {n}"
      logInfo "PASS SAME produced original Cartier lift + SAME global Omega map + actual canonical Cartier unit point norms"
      logInfo m!"LITERAL_ACTUAL_CARTIER_TENSOR_NORM: {ex}"
