import FaltingsRRActualArithmeticPointMaps10

/-! Plain full-type and fatal transitive standard-axiom audit.
The imported BaseChange14 artifact retains its recorded historical source exception. -/
set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The arithmetic point maps owner audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticExteriorToPointLambda,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticPointLambdaEquiv] do
    let err ← IO.getStderr
    err.putStrLn s!"ARITHMETIC_POINT_MAPS AUDIT TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"ARITHMETIC_POINT_MAPS AUDIT TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"ARITHMETIC_POINT_MAPS AUDIT AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    err.putStrLn s!"ARITHMETIC_POINT_MAPS AUDIT AXIOMS RETURNED {name}"
    err.flush
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original arithmetic point maps owner {name}: {axioms}"
