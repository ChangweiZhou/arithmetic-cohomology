import RequestProject.ClosedImmersion.ModuleCohomologyNaturality
import RequestProject.SerreLambda.CommonCechFiniteModel

set_option autoImplicit false
set_option Elab.async false
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original closed-immersion naturality requires ordinary kernel checking"
  for name in [
    ``ArithCoh.ClosedImmersion.closedImmersion_sheafH_linearEquiv_naturality,
    ``ArithCoh.ClosedImmersion.closedImmersion_sheafH_over_linearEquiv_naturality,
    ``ArithCoh.ClosedImmersion.arithmeticCurve_sheafH_linearEquiv_naturality] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original closed-immersion naturality {name}: {axioms}"
