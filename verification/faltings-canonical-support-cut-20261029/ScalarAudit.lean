import RequestProject.Faltings.Calculus.ActualHorizontalSupportScalarEvaluation
import Lean
#print axioms ArithCoh.Faltings.RiemannRochConstruction.SupportPointScalar.actualHorizontalSupport_ambient_evaluation
#check @ArithCoh.Faltings.RiemannRochConstruction.SupportPointScalar.actualHorizontalSupport_ambient_evaluation
open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.SupportPointScalar.actualHorizontalSupport_ambient_evaluation)
    forallTelescopeReducing t fun xs body => do
      unless xs.size == 13 do throwError "unexpected actual evaluation inputs {xs.size}"
      unless ← isProp body do throwError "not Prop"
      unless body.getAppFn.isConstOf ``Eq do throwError "not literal equality"
      for n in [``ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalPointEvaluation,
        ``ArithCoh.Faltings.RiemannRochConstruction.actualHorizontalResidueDivisorPoint,
        ``ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric.actualHorizontalResidueCanonicalLift,
        ``ArithCoh.Jorgenson.OmegaAdjKaehler.ambientToFibre] do
        unless (body.find? (fun e => e.isConstOf n)).isSome do throwError "missing actual scalar map {n}"
      logInfo "PASS WHOLE actual ambient-section scalar through produced horizontal support square,exact13inputs/no comparison premise"
