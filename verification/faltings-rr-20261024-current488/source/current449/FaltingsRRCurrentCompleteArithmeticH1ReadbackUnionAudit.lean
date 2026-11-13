import FaltingsOriginalCompleteArithmeticH1Readback
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/- New current validation of the one original private mathematical declaration
in FaltingsOriginalCompleteArithmeticH1Readback, with the actual model/product/row/frames
Actual mixed union. The selected primary is unchanged, SHA-256:
b9cf0b9252a69147d53c6cd8be630e5efb5df8df08b4d4f1ea3faefefb913547.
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
    throwError "Arithmetic H1 readback audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "ARITHMETIC_H1_READBACK_AUDIT99 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsOriginalCompleteArithmeticH1Readback
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH1_original_cycle_class] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original arithmetic H1 readback declaration: {name}"
    err.putStrLn s!"ARITHMETIC_H1_READBACK_AUDIT99 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"ARITHMETIC_H1_READBACK_AUDIT99 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"ARITHMETIC_H1_READBACK_AUDIT99 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original arithmetic H1 readback declaration {name}: {axioms}"
    err.putStrLn s!"ARITHMETIC_H1_READBACK_AUDIT99 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "ARITHMETIC_H1_READBACK_AUDIT99 COMPLETE ALL 1 DECLARATION"
  err.flush
