import RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
import Lean

#print axioms ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPoint_omegaAdjKaehler_pointFibre_div_jacobian
#print axioms ArithCoh.RelativeCanonical.geometricComplexPointFibreCoordinates_section
#print axioms ArithCoh.RelativeCanonical.geometricComplexPointSection_smul
#print axioms ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.actualPoint_omegaAdjKaehler_coefficient_div_jacobian
#print axioms ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.actualPoint_differential_ne_zero
#check @ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPoint_omegaAdjKaehler_pointFibre_div_jacobian

open Lean Elab Command Meta in
run_cmd do
  liftTermElabM do
    let t ← inferType (← mkConstWithFreshMVarLevels
      ``ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPoint_omegaAdjKaehler_pointFibre_div_jacobian)
    forallTelescopeReducing t fun _ ty => do
      unless ← isProp ty do throwError "actual whole-point producer is not a proved proposition"
      let ex ← withTransparency .all (whnf ty)
      unless ex.getAppFn.isConstOf ``And do
        throwError "missing literal point-map equality AND same-map norm equality"
      unless (ex.find? (fun e => e.isConstOf ``ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso)).isSome do
        throwError "formula does not refer to SAME actual global omegaAdjKaehlerIso"
      forallTelescopeReducing (ex.getArg! 0) fun xs body => do
        unless xs.size == 1 && body.getAppFn.isConstOf ``Eq do
          throwError "first formula is not equality on EVERY actual point-fibre vector"
      forallTelescopeReducing (ex.getArg! 1) fun xs body => do
        unless xs.size == 2 && body.getAppFn.isConstOf ``Eq do
          throwError "second formula is not SAME-map norm equality for EVERY weight/vector"
      logInfo "PASS literal whole-point equality + SAME-global-e + same-map absolute-norm equality"
      logInfo m!"LITERAL_FORMULA: {ex}"
