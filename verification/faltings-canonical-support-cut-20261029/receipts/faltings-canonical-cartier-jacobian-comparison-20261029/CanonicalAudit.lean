import RequestProject.Faltings.Calculus.ActualCanonicalCartierJacobianComparison
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalOriginalCartier.actualCanonicalCartierEquation_original
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalOriginalCartier.actualCanonicalCartierEquation_original
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalOriginalCartier.actualCanonicalCartierJacobian_original
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalOriginalCartier.actualCanonicalCartierJacobian_original
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalOriginalCartier.actualCanonicalCartierComplexJacobian_original
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalOriginalCartier.actualCanonicalCartierComplexJacobian_original
#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalOriginalCartier.actualCanonicalCartierPointJacobian_original
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalOriginalCartier.actualCanonicalCartierPointJacobian_original
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalOriginalCartier.actualCanonicalCartierPointJacobian_original)
    forallTelescopeReducing t fun xs body => do
      unless xs.size == 14 do throwError "unexpected input/comparison premise count {xs.size}"
      unless ← isProp body do throwError "not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal scalar equality"
      for n in [``ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.actualCartierFrameAmbientLift,
        ``ArithCoh.Faltings.RiemannRochConstruction.actualResidueAmbientEquation,
        ``ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalPointEvaluation,
        ``ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalJacobian] do
        unless (body.find? (fun e => e.isConstOf n)).isSome do throwError "missing SAME original Cartier/J datum {n}"
      logInfo "PASS SAME canonical/original Cartier point Jacobian,literal actual scalar equality,exact14inputs/no Jacobian comparison or nonvanishing premise"
      logInfo m!"ACTUAL_CARTIER_JACOBIAN_POINT_TYPE: {body}"
