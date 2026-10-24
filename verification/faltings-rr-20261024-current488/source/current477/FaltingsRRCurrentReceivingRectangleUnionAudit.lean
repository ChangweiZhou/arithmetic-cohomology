import FaltingsOriginalReceivingPositiveLifts
import FaltingsOriginalRectangleConnectingApplication
import FaltingsOriginalReceivingRectangleClass
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/- Exact named/private audits for the three original receiving providers in the
actual model/product/row/frames union. All ordinary primaries must pass first.
This is current validation, not final arithmetic insertion acceptance.
Display elision only: proof terms, deep subterms and pretty-printer output may
be elided. Exact #check elaboration and fatal transitive axiom checks remain.
No declaration is restated, replaced or reproved by this audit. -/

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
    throwError "Receiving rectangle audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "RECEIVING_RECTANGLE_AUDIT107 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingPositiveLifts
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingPositiveLifts,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingPositiveLifts
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalPositiveLift_zero,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingPositiveLifts
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingPositiveClosed,
    Lean.mkPrivateNameCore `FaltingsOriginalRectangleConnectingApplication
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalRectangleConnectingClass,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalModuleAbPushforwardFunctor,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalModuleAbPushforward_hom,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalModuleAbPushforward_closed,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalModuleAbPushforward_comp_eq,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalModuleAbPushforward_shortExact,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleTargetRow,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleTargetRow_shortExact,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleTargetCover,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleTargetCover_cov,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleConnecting_sameRow,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleReceivingA,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleReceivingB,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleReceivingC,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleReceivingC_closed,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleReceivingCB,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.originalRectangleReceivingBA,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingRectangleClass
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingRectangleClass] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original receiving declaration: {name}"
    err.putStrLn s!"RECEIVING_RECTANGLE_AUDIT107 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"RECEIVING_RECTANGLE_AUDIT107 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"RECEIVING_RECTANGLE_AUDIT107 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original receiving declaration {name}: {axioms}"
    err.putStrLn s!"RECEIVING_RECTANGLE_AUDIT107 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "RECEIVING_RECTANGLE_AUDIT107 COMPLETE ALL 21 DECLARATIONS"
  err.flush
