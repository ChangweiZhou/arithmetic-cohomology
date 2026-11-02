import RequestProject.SerreLambda.FullCechAtlasComparison
set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [``ArithCoh.SerreLambda.atlasCech_cover, ``ArithCoh.SerreLambda.atlasCech_acyclic, ``ArithCoh.SerreLambda.fullAtlasPositiveHomologyEquiv, ``ArithCoh.SerreLambda.fullAtlasZeroHomologyEquiv, ``ArithCoh.SerreLambda.fullAtlasHomologyEquiv, ``ArithCoh.SerreLambda.fullArithmeticCechHomology_finite] do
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
