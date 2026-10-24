import FaltingsRROriginalQuotientH0CoercionTransport02Check
import FaltingsRROriginalQuotientH0StoredFunctionApplication01
import FaltingsRROriginalQuotientH0TmulOriginal07Check
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/- Checked current469 mixed audit for the exact coercion, stored-function, and
original pure-tensor quotient H0 owners. All six explicitly named def/theorem
declarations are included, including both private partial Lean.Expr helpers.
Generated elaborator/compiler auxiliaries and syntax registrations are not
independent mathematical declarations and are not enumerated here.

The actual model/product/row/frames union is loaded. Each exact #check command
elaborates the complete original type. Only display is bounded: proof terms,
deep subterms, and terms beyond 5000 pretty-printer steps may be elided.
Ordinary kernel checking and fatal standard-only transitive collectAxioms gates
remain required. No proof is restated, replaced, or weakened. -/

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
    throwError "Original quotient H0 computation audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "QUOTIENT_H0_COMPUTATION_AUDIT107 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0CoercionTransport02Check
      `ArithCoh.Faltings.RiemannRochConstruction.originalQuotientLinearEquiv_rec_apply,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0StoredFunctionApplication01
      `ArithCoh.Faltings.RiemannRochConstruction.originalQuotientMotiveHeadLets,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0StoredFunctionApplication01
      `ArithCoh.Faltings.RiemannRochConstruction.originalQuotientCompareHead,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0StoredFunctionApplication01
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections_support_apply,
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalQuotientH0_tmul,
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalQuotientH0_tmul_original] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original quotient H0 computation declaration: {name}"
    err.putStrLn s!"QUOTIENT_H0_COMPUTATION_AUDIT107 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"QUOTIENT_H0_COMPUTATION_AUDIT107 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"QUOTIENT_H0_COMPUTATION_AUDIT107 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original quotient H0 computation declaration {name}: {axioms}"
    err.putStrLn s!"QUOTIENT_H0_COMPUTATION_AUDIT107 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "QUOTIENT_H0_COMPUTATION_AUDIT107 COMPLETE ALL 6 DECLARATIONS"
  err.flush
