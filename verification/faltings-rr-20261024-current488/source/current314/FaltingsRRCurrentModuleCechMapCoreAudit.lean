import RequestProject.PNSerreDuality.ModuleCechMapCore

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original general Čech maps require ordinary kernel checking"
  for name in [
    ``ArithCoh.PNSerre.actualModuleCochains,
    ``ArithCoh.PNSerre.moduleCechLinearMap,
    ``ArithCoh.PNSerre.moduleCechLinearMap_apply,
    ``ArithCoh.PNSerre.moduleCechLinearMap_comp,
    ``ArithCoh.PNSerre.moduleCechLinearMap_zero,
    ``ArithCoh.PNSerre.moduleCechLinearMap_d] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original general Čech map {name}: {axioms}"
