import FaltingsOriginalDeltaSquare
import FaltingsOriginalDeltaSquareContinuation
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/- New current checked component plain importing real mixed-union audit of all 23
explicitly named mathematical declarations in the exact original delta square
owner and continuation. The owner counts are 20/3. All explicit private
names use their exact owner module and fully qualified user name. These two
sources have no explicitly named local instances. Their twelve anonymous local
instances are covered transitively wherever reached; no anonymous or generated
macro/elaborator implementation name is guessed. There are no named top-level
MetaM helper definitions in these two sources.

Original sources remain unchanged. Exact source hashes and declaration lines
are recorded in this packet's manifest. The completed current481 ordinary importing audit and exact primary checks
are bound in the evidence. This is not full arithmetic insertion acceptance. This
is actual original-square revalidation, not a substitute square or new proof.
No archive was searched and no historical acceptance is asserted here.

Display elision only: printed types may omit proof terms, deep subterms, or
terms past the pretty-printer step limit. Every exact #check elaboration,
ordinary-kernel guard, and fatal transitive collectAxioms check remains required.
This audit does not restate, replace, or reprove any original declaration. -/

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
    throwError "Original delta square audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "ORIGINAL_DELTA_SQUARE_AUDIT111 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalInsertionCycle_of_lifts,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalKernel_direct_value,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.originalH1_coefficient_top_cast,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.originalCechClass_eq_of_cochain,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalInsertionH1_tensor_cochain,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalInsertionH1_tensor_class,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalInsertionH1_receiving_class,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalInsertionH1_left_readback,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingUnit_top_typed,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientMap,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingUnit_top,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingH0_topSection,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingH0_sectionCancel,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingH0_mkSection,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingH0_sectionClass,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientH0_typed,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingClosedH0,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingClosedH0_sections,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientSection_typed,
    Lean.mkPrivateNameCore `FaltingsOriginalDeltaSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientH0Class_typed,
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientH0Class,
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalDeltaSquare_cech,
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalDeltaSquare_tmul] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original delta square declaration: {name}"
    err.putStrLn s!"ORIGINAL_DELTA_SQUARE_AUDIT111 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"ORIGINAL_DELTA_SQUARE_AUDIT111 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"ORIGINAL_DELTA_SQUARE_AUDIT111 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original delta square declaration {name}: {axioms}"
    err.putStrLn s!"ORIGINAL_DELTA_SQUARE_AUDIT111 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "ORIGINAL_DELTA_SQUARE_AUDIT111 COMPLETE ALL 23 DECLARATIONS"
  err.flush
