import FaltingsRRActualCompatiblePointRow
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import FaltingsRRActualArithmeticQuotientPoint
import FaltingsRRActualCompatiblePointMaps
import FaltingsRROriginalRetainedTransportCore
import Lean

/-! Fresh current-union acceptance gate, not inherited historical acceptance.
pp.maxSteps bounds display only. Each actual declaration is elaborated by
#check at its full existing type and its complete transitive axioms are checked.
Only the newly validated same-module left-only PointRow prefix is imported; no MiddlePoint, generator candidate or ArithmeticInsertionPoint03 candidate is imported. -/
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
set_option pp.all false
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.proofs false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 20
set_option pp.maxSteps 5000
open Lean Elab Command
run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "The determinant endpoint requires ordinary kernel checking"
  for name in [
    `ArithCoh.Faltings.RiemannRochConstruction.originalCompatiblePointLeft_transport] do
    unless (← Lean.getEnv).contains name do
      throwError "Required original determinant declaration is missing: {name}"
    let err ← IO.getStderr
    err.putStrLn s!"HORIZONTAL_ENDPOINT AUDIT TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"HORIZONTAL_ENDPOINT AUDIT TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"HORIZONTAL_ENDPOINT AUDIT AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in determinant endpoint {name}: {axioms}"
    err.putStrLn s!"HORIZONTAL_ENDPOINT AUDIT AXIOMS RETURNED {name}"
    err.flush
