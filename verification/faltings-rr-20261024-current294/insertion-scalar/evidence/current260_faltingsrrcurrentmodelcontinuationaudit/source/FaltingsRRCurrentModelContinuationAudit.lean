import RequestProject.SerreLambda.IntegralModelDeterminant
import Lean

set_option autoImplicit false
set_option Elab.async false
set_option pp.universes true
set_option pp.explicit true
open Lean Elab Command

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required"
  for name in [
      ``ArithCoh.SerreLambda.modelDeterminantComparison,
      ``ArithCoh.SerreLambda.modelDeterminantComparison_unique,
      ``ArithCoh.SerreLambda.modelDeterminantComparison_refl,
      ``ArithCoh.SerreLambda.modelDeterminantComparison_trans] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing original declaration {name}"
    let err ← IO.getStderr
    err.putStrLn s!"MODEL CONTINUATION TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"MODEL CONTINUATION TYPE RETURNED {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n =>
      n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom for {name}: {axioms}"
    err.putStrLn s!"MODEL CONTINUATION AXIOMS RETURNED {name}"
    err.flush
