import FaltingsRROriginalSupportH0SectionsApplyCheck
import FaltingsRROriginalQuotientTensorNormalization07Check
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/- New current validation of two original supported quotient computation laws.
The two primary source files remain byte-identical to their current selections.
Historical acceptance is not asserted. The actual model/product/row/frames
combined environment is imported below, with no declaration reproof.
Display elision only: type printing omits proof/deep subterms and is bounded.
Exact #check elaboration and fatal transitive axiom checks remain unchanged. -/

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
    throwError "Support tensor audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "SUPPORT_TENSOR_AUDIT461 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsRROriginalSupportH0SectionsApplyCheck
      `ArithCoh.Faltings.RiemannRochConstruction.originalSupportH0Sections_apply,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientTensorNormalization07Check
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupportComplexSections_tmul] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original support tensor declaration: {name}"
    err.putStrLn s!"SUPPORT_TENSOR_AUDIT461 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"SUPPORT_TENSOR_AUDIT461 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"SUPPORT_TENSOR_AUDIT461 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original support tensor declaration {name}: {axioms}"
    err.putStrLn s!"SUPPORT_TENSOR_AUDIT461 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "SUPPORT_TENSOR_AUDIT461 COMPLETE ALL 2 DECLARATIONS"
  err.flush
