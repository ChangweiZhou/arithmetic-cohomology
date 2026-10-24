import FaltingsOriginalConnectingIsoTransport
import FaltingsOriginalArithmeticInsertionRepresentative
import FaltingsOriginalPositiveTensorLifts
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/- New current validation of seventeen exact named declarations across the
original iso connecting transport, arithmetic insertion representative, and
positive tensor lifts owners. Only the first two owners' obsolete H0 owner
Dependency lines are redirected to the existing canonical LES-compatible owner.
All original statements, proof bodies, local instances and private identities
remain unchanged. No historical acceptance is transferred.

Display elision only: printed types may omit proof terms, deep subterms, or
terms past the pretty-printer step limit. Every exact #check elaboration,
ordinary-kernel guard, and fatal transitive collectAxioms check remains required.
The audit retains the actual model/product/row/frames mixed union. -/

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
    throwError "Original square inputs audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "ORIGINAL_SQUARE_INPUTS_AUDIT102 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsOriginalConnectingIsoTransport
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalIsoPushforward_extClass,
    Lean.mkPrivateNameCore `FaltingsOriginalConnectingIsoTransport
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalIsoAdjunction_connecting_product,
    Lean.mkPrivateNameCore `FaltingsOriginalConnectingIsoTransport
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalIsoCohomology_connecting,
    Lean.mkPrivateNameCore `FaltingsOriginalArithmeticInsertionRepresentative
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechConnectingRepresentative,
    Lean.mkPrivateNameCore `FaltingsOriginalArithmeticInsertionRepresentative
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalInsertionCechLifts,
    Lean.mkPrivateNameCore `FaltingsOriginalArithmeticInsertionRepresentative
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalInsertionCechClass,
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
      throwError "Missing exact original original square input declaration: {name}"
    err.putStrLn s!"ORIGINAL_SQUARE_INPUTS_AUDIT102 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"ORIGINAL_SQUARE_INPUTS_AUDIT102 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"ORIGINAL_SQUARE_INPUTS_AUDIT102 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original original square input declaration {name}: {axioms}"
    err.putStrLn s!"ORIGINAL_SQUARE_INPUTS_AUDIT102 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "ORIGINAL_SQUARE_INPUTS_AUDIT102 COMPLETE ALL 17 DECLARATIONS"
  err.flush
