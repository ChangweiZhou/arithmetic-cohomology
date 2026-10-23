import FaltingsRROriginalRetainedTransportCore

/-! Mandatory full-type and fatal transitive
standard-only audit. Printing axioms alone is not acceptance. -/
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The original transport/consumer audit requires ordinary kernel checking"
  for name in [
    Lean.mkPrivateNameCore `FaltingsRROriginalRetainedTransportCore `ArithCoh.Faltings.RiemannRochConstruction.retainedTopTransport_trans,
    Lean.mkPrivateNameCore `FaltingsRROriginalRetainedTransportCore `ArithCoh.Faltings.RiemannRochConstruction.retainedCohomologyTransport_trans,
    ``ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalKernelPointLambdaEquiv] do
    let err ← IO.getStderr
    err.putStrLn s!"RETAINED_TRANSPORT AUDIT TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"RETAINED_TRANSPORT AUDIT TYPE RETURNED {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original transport/consumer {name}: {axioms}"
