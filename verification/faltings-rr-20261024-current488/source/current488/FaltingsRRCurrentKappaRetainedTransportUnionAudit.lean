import FaltingsOriginalKappaLambdaAssembly
import FaltingsRROriginalRetainedTransportCore
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/- Six exact original Kappa/retained determinant declarations in the real mixed
model/product/row/frames union. Primaries must complete ordinary current checks.
The original maps, full H1 and all hypotheses remain unchanged.
Display elision only: printed proof terms/deep terms/step-limited text may be
elided, but every exact #check and fatal transitive axiom gate remains required.
This component audit does not establish the final arithmetic insertion theorem. -/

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
    throwError "Kappa retained audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "KAPPA_RETAINED_AUDIT112 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsOriginalKappaLambdaAssembly
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalConnectingSquare,
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalKernelCohomology_bijective,
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalTwistDownOrderedPointLambdaEquiv,
    Lean.mkPrivateNameCore `FaltingsRROriginalRetainedTransportCore
      `ArithCoh.Faltings.RiemannRochConstruction.retainedTopTransport_trans,
    Lean.mkPrivateNameCore `FaltingsRROriginalRetainedTransportCore
      `ArithCoh.Faltings.RiemannRochConstruction.retainedCohomologyTransport_trans,
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalKernelPointLambdaEquiv] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original kappa retained declaration: {name}"
    err.putStrLn s!"KAPPA_RETAINED_AUDIT112 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"KAPPA_RETAINED_AUDIT112 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"KAPPA_RETAINED_AUDIT112 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original kappa retained declaration {name}: {axioms}"
    err.putStrLn s!"KAPPA_RETAINED_AUDIT112 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "KAPPA_RETAINED_AUDIT112 COMPLETE ALL 6 DECLARATIONS"
  err.flush
