import RequestProject.DRR.Divisor.CurveInsertionH0Naturality

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Actual connecting requires ordinary kernel checking"
  for name in [
    ``ArithCoh.DRR.Divisor.curveInsertionH0_injection,
    ``ArithCoh.DRR.Divisor.curveInsertionH0_projection] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in actual connecting {name}: {axioms}"
