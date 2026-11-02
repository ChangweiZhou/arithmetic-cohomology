import FaltingsRRActualCompatibleArithmeticRowMaps

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original arithmetic row requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH0Left,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH1Left,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH0Middle,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH1Middle,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH0Quotient] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original arithmetic row {name}: {axioms}"
