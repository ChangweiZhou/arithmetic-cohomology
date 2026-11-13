import RequestProject.SerreLambda.FullCechTruncationCohomologyCompatible
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [``ArithCoh.SerreLambda.twoTermCochainX, ``ArithCoh.SerreLambda.twoTermCochainD, ``ArithCoh.SerreLambda.twoTermCochain, ``ArithCoh.SerreLambda.twoTermCochain_d_zero, ``ArithCoh.SerreLambda.twoTermCochain_d_succ, ``ArithCoh.SerreLambda.fullCechTruncationComplex, ``ArithCoh.SerreLambda.fullCechTruncationInclusion, ``ArithCoh.SerreLambda.fullCechTruncationInclusion_f_zero, ``ArithCoh.SerreLambda.fullCechTruncationInclusion_f_one, ``ArithCoh.SerreLambda.fullCechTruncationInclusion_f_ge_two, ``ArithCoh.SerreLambda.fullCechTruncationInclusion_quasiIsoAt_zero, ``ArithCoh.SerreLambda.fullCechTruncationH1Data, ``ArithCoh.SerreLambda.fullCechTruncationShortMap, ``ArithCoh.SerreLambda.fullCechTruncationH1MapData, ``ArithCoh.SerreLambda.fullCechTruncationInclusion_quasiIsoAt_one, ``ArithCoh.SerreLambda.fullCechTruncationComplex_exactAt, ``ArithCoh.SerreLambda.fullCechTruncationInclusion_quasiIso] do
    let err ← IO.getStderr
    err.putStrLn s!"TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TYPE RETURNED {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom"
