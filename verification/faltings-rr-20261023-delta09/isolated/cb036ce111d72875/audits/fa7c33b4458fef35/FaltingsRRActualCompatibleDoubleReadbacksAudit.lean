import FaltingsRRActualCompatibleDoubleReadbacks

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original readback audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleCancel_natural,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH0_subtype,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalDoubleFiniteH1_mk] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original double readback {name}: {axioms}"
