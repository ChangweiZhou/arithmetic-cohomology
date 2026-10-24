import FaltingsOriginalProjectionSquare
import FaltingsOriginalProjectionSquareContinuation
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/- New current checked component plain importing real mixed-union audit of all 11
explicitly named mathematical declarations in the exact original projection square
owner and continuation. The owner counts are 9/2. All explicit private
names use their exact owner module and fully qualified user name. These two
sources have no explicitly named local instances. Their twelve anonymous local
instances are covered transitively wherever reached; no anonymous or generated
macro/elaborator implementation name is guessed. There are no named top-level
MetaM helper definitions in these two sources.

Original sources remain unchanged. Exact source hashes and declaration lines
are recorded in this packet's manifest. The completed current484 ordinary importing audit and exact primary checks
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
    throwError "Original projection square audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "ORIGINAL_PROJECTION_SQUARE_AUDIT111 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
      `ArithCoh.Faltings.RiemannRochConstruction.originalToCoch_zero_section,
    Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
      `ArithCoh.Faltings.RiemannRochConstruction.originalH0_section_cycle,
    Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
      `ArithCoh.Faltings.RiemannRochConstruction.originalH0_mappedCycle_of_augmented,
    Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
      `ArithCoh.Faltings.RiemannRochConstruction.originalH0_coefficient_top_cast,
    Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH0_original_cycle,
    Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
      `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH0_original_cycle,
    Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_original_zero_cycle,
    Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_original_zero_cycle_cochain,
    Lean.mkPrivateNameCore `FaltingsOriginalProjectionSquare
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalProjection_direct_value,
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalProjectionSquare_tmul,
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalProjectionSquare] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original projection square declaration: {name}"
    err.putStrLn s!"ORIGINAL_PROJECTION_SQUARE_AUDIT111 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"ORIGINAL_PROJECTION_SQUARE_AUDIT111 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"ORIGINAL_PROJECTION_SQUARE_AUDIT111 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original projection square declaration {name}: {axioms}"
    err.putStrLn s!"ORIGINAL_PROJECTION_SQUARE_AUDIT111 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "ORIGINAL_PROJECTION_SQUARE_AUDIT111 COMPLETE ALL 11 DECLARATIONS"
  err.flush
