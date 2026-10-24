import RequestProject.SerreLambda.CommonCechH0Naturality

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original common Cech naturality requires ordinary kernel checking"
  for name in [
    ``ArithCoh.SerreLambda.moduleCechLinearMap_sectionCocycle,
    ``ArithCoh.SerreLambda.commonCechAmbientH0,
    ``ArithCoh.SerreLambda.commonCechAmbientCohomologyMap,
    ``ArithCoh.SerreLambda.commonCechAmbientH0_symm_naturality,
    ``ArithCoh.SerreLambda.commonCechAmbientH0_naturality,
    ``ArithCoh.SerreLambda.commonCechTruncationH0_naturality] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original common Cech naturality {name}: {axioms}"
