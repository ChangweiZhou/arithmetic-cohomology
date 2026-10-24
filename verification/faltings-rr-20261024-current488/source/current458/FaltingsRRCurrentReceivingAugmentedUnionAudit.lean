import FaltingsOriginalReceivingAugmented
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/- New current validation of the five original private mathematical declarations
in FaltingsOriginalReceivingAugmented, with the actual model/product/row/frames
Actual mixed union. The selected primary is unchanged, SHA-256:
96bc0ed2ad9bfa71bcaf20bc8aa1e1ba065e4203ff1efcbb0c7a78ba98c2ae09.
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
    throwError "Receiving augmented audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "RECEIVING_AUGMENTED_AUDIT103 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingAugmented
      `ArithCoh.Faltings.RiemannRochConstruction.originalPulledUnitRestriction_smul,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingAugmented
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalAugmentedUnitValue,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingAugmented
      `ArithCoh.Faltings.RiemannRochConstruction.originalModuleRestriction_comp,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingAugmented
      `ArithCoh.Faltings.RiemannRochConstruction.originalModuleSheafToAb_app,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingAugmented
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingAugmented] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original receiving augmented declaration: {name}"
    err.putStrLn s!"RECEIVING_AUGMENTED_AUDIT103 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"RECEIVING_AUGMENTED_AUDIT103 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"RECEIVING_AUGMENTED_AUDIT103 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original receiving augmented declaration {name}: {axioms}"
    err.putStrLn s!"RECEIVING_AUGMENTED_AUDIT103 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "RECEIVING_AUGMENTED_AUDIT103 COMPLETE ALL 5 DECLARATIONS"
  err.flush
