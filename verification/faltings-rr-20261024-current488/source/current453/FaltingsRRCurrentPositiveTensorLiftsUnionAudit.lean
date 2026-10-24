import FaltingsOriginalPositiveTensorLifts
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/- New current validation of the eleven original named private declarations, including the four proof-construction utilities
in FaltingsOriginalPositiveTensorLifts, with the actual model/product/row/frames
Actual mixed union. The selected primary is unchanged, SHA-256:
8fd36a3e251a1e46008fe4a36163efb15ae319b3e3527da292ead0fd0cb953f4.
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
    throwError "Positive tensor lifts audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "POSITIVE_TENSOR_LIFTS_AUDIT101 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
      `coefficientAliasHead,
    Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
      `originalScalarNode,
    Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorImage,
    Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorCochain,
    Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorCochain_conc,
    Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
      `ArithCoh.Faltings.RiemannRochConstruction.positiveNormalizeScalarAliases,
    Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift,
    Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift_toCoch,
    Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift_d,
    Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
      `ArithCoh.Faltings.RiemannRochConstruction.positiveOriginalFinDecidableEqSeed,
    Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift_naturality] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original positive tensor lifts declaration: {name}"
    err.putStrLn s!"POSITIVE_TENSOR_LIFTS_AUDIT101 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"POSITIVE_TENSOR_LIFTS_AUDIT101 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"POSITIVE_TENSOR_LIFTS_AUDIT101 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original positive tensor lifts declaration {name}: {axioms}"
    err.putStrLn s!"POSITIVE_TENSOR_LIFTS_AUDIT101 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "POSITIVE_TENSOR_LIFTS_AUDIT101 COMPLETE ALL 11 DECLARATIONS"
  err.flush
