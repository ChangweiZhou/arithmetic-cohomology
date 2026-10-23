import FaltingsRRActualCompatibleArithmeticRow

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original arithmetic row requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmetic_projection,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmetic_connecting,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmetic_inclusion1] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original arithmetic row {name}: {axioms}"
