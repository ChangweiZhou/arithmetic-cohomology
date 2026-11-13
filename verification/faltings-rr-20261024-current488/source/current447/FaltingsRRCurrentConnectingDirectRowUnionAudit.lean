import FaltingsOriginalConnectingDirectRow
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/- New current validation of the three original private mathematical declarations
in FaltingsOriginalConnectingDirectRow, with the actual model/product/row/frames
combined import environment. The selected primary is unchanged, SHA-256:
cb6bf5e7dee9998445ccb6069ec26baa435d09d3002944517c2e7c1d75b57a8b.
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
    throwError "Connecting direct row audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "CONNECTING_DIRECT_ROW_AUDIT98 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectOriginalCoefficient,
    Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectOriginalCoefficient_naturality,
    Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectInsertionRowMorphism] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original connecting direct row declaration: {name}"
    err.putStrLn s!"CONNECTING_DIRECT_ROW_AUDIT98 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"CONNECTING_DIRECT_ROW_AUDIT98 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"CONNECTING_DIRECT_ROW_AUDIT98 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original connecting direct row declaration {name}: {axioms}"
    err.putStrLn s!"CONNECTING_DIRECT_ROW_AUDIT98 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "CONNECTING_DIRECT_ROW_AUDIT98 COMPLETE ALL 3 DECLARATIONS"
  err.flush
