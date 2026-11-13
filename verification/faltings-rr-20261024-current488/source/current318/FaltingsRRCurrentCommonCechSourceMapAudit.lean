import RequestProject.SerreLambda.CommonCechSourceMap

/- Mandatory full-type and fatal transitive standard-axiom audit of the original actual Cech source maps. -/
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [
    `ArithCoh.SerreLambda.commonCechTruncationMap,
    `ArithCoh.SerreLambda.commonCechTruncationMap_id,
    `ArithCoh.SerreLambda.commonCechTruncationMap_comp,
    `ArithCoh.SerreLambda.commonCechTruncationIso,
    `ArithCoh.SerreLambda.commonCechTruncationMap_isQuasiIso] do
    let err ← IO.getStderr
    err.putStrLn s!"CECH_SOURCE_MAP AUDIT TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"CECH_SOURCE_MAP AUDIT TYPE RETURNED {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original Cech source maps {name}: {axioms}"
