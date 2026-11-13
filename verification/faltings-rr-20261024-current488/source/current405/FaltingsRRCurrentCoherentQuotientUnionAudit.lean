import FaltingsRRActualCompatibleQuotientCoordinate
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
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
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleQuotientExterior,
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleQuotientExterior_tmul,
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleQuotientPointExterior,
    ``ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension.originalCompatibleQuotientPointExterior_tmul] do
    unless (← Lean.getEnv).contains name do
      throwError "The exact original quotient-coordinate declaration is missing: {name}"
    let err ← IO.getStderr
    err.putStrLn s!"TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom for {name}: {axioms}"
    err.putStrLn s!"AXIOMS RETURNED {name}"
    err.flush
