import FaltingsRRActualCompatiblePointMaps
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/-! Mandatory full-type and fatal transitive axiom gate for this current-source endpoint.
This audit does not reuse or assert the existence of any historical artifact. -/
/- Display elision only: printed proof terms/deep terms/step-limited output may
be elided. The complete existing exact #check and fatal axiom-gate block below
is preserved byte-for-byte, including its original names and quotations.
The additional imports test the actual model/product/row/frames union. -/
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
    throwError "The determinant endpoint requires ordinary kernel checking"
  for name in [
    `ArithCoh.Faltings.RiemannRochConstruction.originalCompatiblePointH0Left,
    `ArithCoh.Faltings.RiemannRochConstruction.originalCompatiblePointH1Left,
    `ArithCoh.Faltings.RiemannRochConstruction.originalCompatiblePointH0Middle,
    `ArithCoh.Faltings.RiemannRochConstruction.originalCompatiblePointH1Middle] do
    let err ← IO.getStderr
    err.putStrLn s!"HORIZONTAL_ENDPOINT AUDIT TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"HORIZONTAL_ENDPOINT AUDIT TYPE RETURNED {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in determinant endpoint {name}: {axioms}"
