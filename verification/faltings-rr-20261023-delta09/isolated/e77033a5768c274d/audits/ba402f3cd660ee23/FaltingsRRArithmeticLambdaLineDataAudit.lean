import RequestProject.SerreLambda.ArithmeticLambdaLineData

/-! Plain full-type and fatal transitive standard-axiom audit.
 -/
set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The ARITHMETIC_LAMBDA_DATA audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.SerreLambda.integralDeterminantData,
    ``ArithCoh.SerreLambda.arithmeticModelLambdaLine,
    ``ArithCoh.SerreLambda.arithmeticLambdaLine] do
    let err ← IO.getStderr
    err.putStrLn s!"ARITHMETIC_LAMBDA_DATA AUDIT TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"ARITHMETIC_LAMBDA_DATA AUDIT TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"ARITHMETIC_LAMBDA_DATA AUDIT AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    err.putStrLn s!"ARITHMETIC_LAMBDA_DATA AUDIT AXIOMS RETURNED {name}"
    err.flush
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in ARITHMETIC_LAMBDA_DATA {name}: {axioms}"
