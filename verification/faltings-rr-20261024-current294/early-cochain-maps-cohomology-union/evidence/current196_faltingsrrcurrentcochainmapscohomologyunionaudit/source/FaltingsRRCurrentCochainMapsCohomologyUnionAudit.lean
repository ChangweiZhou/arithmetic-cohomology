import RequestProject.SerreLambda.TwoTermCochainMapsCohomologyCompatible
import RequestProject.ProjectiveFiniteness.ArithmeticCurve
import RequestProject.ClosedImmersion.ProjectivePushforward
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [``ArithCoh.SerreLambda.twoTermCochainMap, ``ArithCoh.SerreLambda.twoTermCochainH0Data, ``ArithCoh.SerreLambda.twoTermCochainH1Data, ``ArithCoh.SerreLambda.twoTermCochainH0MapData, ``ArithCoh.SerreLambda.twoTermCochainH1MapData, ``ArithCoh.SerreLambda.twoTermCochainMap_quasiIso, ``ArithCoh.SerreLambda.fullCechTruncationKernelEquiv, ``ArithCoh.SerreLambda.fullCechH0Data, ``ArithCoh.SerreLambda.fullCechTruncationH0MapData, ``ArithCoh.SerreLambda.fullCechTruncationH0MapData_hom, ``ArithCoh.SerreLambda.fullCechTruncationH1MapData_hom] do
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
