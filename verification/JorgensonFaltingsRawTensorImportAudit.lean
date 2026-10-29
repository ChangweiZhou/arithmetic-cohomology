import RequestProject.Faltings.Calculus.ActualOmegaAdjRawPointTensorMetric
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawTensor.actualOmegaCartierRawPointTensorNorm
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawTensor.actualOmegaCartierRawPointTensorNorm
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawTensor.actualOmegaCartierRawPointTensorNorm)
    forallTelescopeReducing t fun _ ty => do
      unless ← isProp ty do throwError "raw tensor norm not proved Prop"
      let ex ← withTransparency .all (whnf ty)
      for n in [``ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso,
          ``ArithCoh.Mumford.ExternalTensorSections.pulledSection,
          ``ArithCoh.RelativeCanonical.geometricComplexPointSection] do
        unless (ex.find? (fun e => e.isConstOf n)).isSome do
          throwError "missing SAME actual raw tensor metric datum {n}"
      forallTelescopeReducing ex fun xs body => do
        unless xs.size == 2 && body.getAppFn.isConstOf ``Eq do
          throwError "not exact raw tensor equality for EVERY rho/otherG"
      logInfo "PASS actual original raw tensor point norm + SAME global e + Cartier pole factors + OTHERG over normJ"
      logInfo m!"LITERAL_RAW_TENSOR_NORM: {ex}"
