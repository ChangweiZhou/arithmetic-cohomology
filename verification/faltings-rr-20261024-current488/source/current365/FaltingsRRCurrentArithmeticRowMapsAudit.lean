import FaltingsRRActualCompatibleArithmeticRowMaps

set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original arithmetic row audit requires ordinary kernel checking"
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH0Left,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH1Left,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH0Middle,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH1Middle,
    ``ArithCoh.Faltings.RiemannRochConstruction.originalCompatibleArithmeticH0Quotient] do
    liftIO <| IO.eprintln s!"ARITHMETIC_ROW_AUDIT TYPE_BEGIN {name}"
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    liftIO <| IO.eprintln s!"ARITHMETIC_ROW_AUDIT TYPE_RETURNED {name}"
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original arithmetic row {name}: {axioms}"
    liftIO <| IO.eprintln s!"ARITHMETIC_ROW_AUDIT FATAL_GATE_PASSED {name}"
