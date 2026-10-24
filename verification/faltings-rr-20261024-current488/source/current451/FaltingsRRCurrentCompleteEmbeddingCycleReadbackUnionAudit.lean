import FaltingsOriginalCompleteEmbeddingCycleReadback
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/- New current validation of the two original private mathematical declarations
in FaltingsOriginalCompleteEmbeddingCycleReadback, with the actual model/product/row/frames
Actual mixed union. The selected primary is unchanged, SHA-256:
77afbcc952d491bed2a824914ab5f7b45b4c619b6003c0863184e42ac617b78d.
No historical acceptance is asserted and no archive was opened.

Display elision only: printed types may omit proof terms, deep subterms, or
terms past the pretty-printer step limit. Every exact #check elaboration,
ordinary-kernel guard, and fatal transitive collectAxioms check remains required.
This audit does not restate, replace, or reprove any declaration. -/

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
    throwError "Embedding cycle readback audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "EMBEDDING_CYCLE_READBACK_AUDIT100 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsOriginalCompleteEmbeddingCycleReadback
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_original_cycle,
    Lean.mkPrivateNameCore `FaltingsOriginalCompleteEmbeddingCycleReadback
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_original_cycle_cochain] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original embedding cycle readback declaration: {name}"
    err.putStrLn s!"EMBEDDING_CYCLE_READBACK_AUDIT100 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"EMBEDDING_CYCLE_READBACK_AUDIT100 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"EMBEDDING_CYCLE_READBACK_AUDIT100 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original embedding cycle readback declaration {name}: {axioms}"
    err.putStrLn s!"EMBEDDING_CYCLE_READBACK_AUDIT100 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "EMBEDDING_CYCLE_READBACK_AUDIT100 COMPLETE ALL 2 DECLARATIONS"
  err.flush
