import FaltingsRRActualInsertionDirectNaturality
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/-!
Checked component, plain-import audit of exactly the two original private theorems in
`FaltingsRRActualInsertionDirectNaturality`.

Selected source SHA-256:
5715c578dcf9344e33fb18f4026c94a7ee39cedc0ad4e3af6bb6c248d6309468

This audit does not restate, replace, or reprove either theorem. It resolves each
original private name from its original module, checks its full type, and fails
if its transitive axiom set contains anything other than `propext`,
`Classical.choice`, or `Quot.sound`. The ordinary current439 importing run passed against the exact current437
primary artifact; the completed receipt and fatal gates are recorded separately.
-/

set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
set_option pp.all true
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.maxSteps 1000000

open Lean Elab Command

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Insertion direct naturality audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "INSERTION_DIRECT_NATURALITY_AUDIT95 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionDirectNaturality
      `ArithCoh.Faltings.RiemannRochConstruction.actualInsertionDirectRaw_naturality,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionDirectNaturality
      `ArithCoh.Faltings.RiemannRochConstruction.actualInsertionDirectH_naturality] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original insertion direct naturality declaration: {name}"
    err.putStrLn s!"INSERTION_DIRECT_NATURALITY_AUDIT95 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"INSERTION_DIRECT_NATURALITY_AUDIT95 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"INSERTION_DIRECT_NATURALITY_AUDIT95 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original insertion direct naturality declaration {name}: {axioms}"
    err.putStrLn s!"INSERTION_DIRECT_NATURALITY_AUDIT95 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "INSERTION_DIRECT_NATURALITY_AUDIT95 COMPLETE"
  err.flush
