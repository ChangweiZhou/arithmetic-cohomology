import RequestProject.DRR.Divisor.CurveInsertionMaps

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Actual curve insertion requires ordinary kernel checking"
  for name in [
    ``ArithCoh.DRR.Divisor.curveInsertionQuotientData,
    ``ArithCoh.DRR.Divisor.curveInsertionQuotientData_lattice,
    ``ArithCoh.DRR.Divisor.curveInsertionToModel,
    ``ArithCoh.DRR.Divisor.curveInsertionToModel_targetChange,
    ``ArithCoh.DRR.Divisor.arithmeticInsertion] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in actual curve insertion {name}: {axioms}"
