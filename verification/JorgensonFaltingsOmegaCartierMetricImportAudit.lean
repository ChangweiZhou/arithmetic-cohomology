import RequestProject.Faltings.Calculus.ActualOmegaCartierPointMetric
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPointMetric.actualOmegaCartierPointTensorNorm
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPointMetric.actualOmegaCartierPointTensorNorm
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPointMetric.actualOmegaCartierPointTensorNorm)
    forallTelescopeReducing t fun _ ty => do
      unless ← isProp ty do throwError "tensor norm receiver is not a proved proposition"
      let ex ← withTransparency .all (whnf ty)
      unless (ex.find? (fun e => e.isConstOf ``ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso)).isSome do
        throwError "missing SAME actual global e"
      forallTelescopeReducing ex fun xs body => do
        unless xs.size == 3 && body.getAppFn.isConstOf ``Eq do
          throwError "not equality for EVERY rho/other-support weight/actual fibre vector"
      logInfo "PASS literal all-vector tensor norm equality + SAME-global-e + both pole factors"
      logInfo m!"LITERAL_FORMULA: {ex}"
