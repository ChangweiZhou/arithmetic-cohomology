import RequestProject.DRR.InsertionMaps.DeterminantDataPullback

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Actual determinant data requires ordinary kernel checking"
  for name in [
    ``ArithCoh.SerreLambda.IntegralDeterminantData.pullback,
    ``ArithCoh.SerreLambda.IntegralDeterminantData.pullback_lattice,
    ``ArithCoh.SerreLambda.IntegralDeterminantData.pullback_rank] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in actual determinant data {name}: {axioms}"
