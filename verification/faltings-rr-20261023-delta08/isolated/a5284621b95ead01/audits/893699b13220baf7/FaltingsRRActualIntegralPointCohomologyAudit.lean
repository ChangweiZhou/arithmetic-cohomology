import FaltingsRRActualIntegralPointCohomology

/-! Full original exported type and fatal transitive standard-axiom audit.
No new mathematical declaration or source changes. -/
set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The original integral-point audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.originalLinearEquivThreeSquare,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalIntegralCohomologyCoordinate,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalIntegralTransport_topCohomology,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalTwoTermTransport_topCohomology] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original integral-point declaration {name}: {axioms}"
