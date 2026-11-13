import FaltingsRRActualInsertionPointInclusions
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/-!
Checked component, plain-import audit of exactly the seven named mathematical
declarations in `FaltingsRRActualInsertionPointInclusions`: the named local
instance `actualInsertionPointHasExt` and the six private inclusion theorems.

Selected source SHA-256:
bb6d7e379dc39e1c14c6f43f4eb5257bfee715c919114ee5e3e850f724ff319b

This audit does not restate, replace, or reprove any declaration. The named local
instance is resolved by its original full name, and each private theorem by its
original module and user name through `Lean.mkPrivateNameCore`. Each full type
is printed with explicit arguments, universes, and full names. The transitive
axiom gate is fatal unless every axiom is `propext`, `Classical.choice`, or
`Quot.sound`. The ordinary current445 importing union audit passed against the exact
current444 primary artifact; completed receipt and fatal gates are recorded.
-/

set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
set_option pp.all true
/- Display-only bounds: exact #check elaboration and transitive collectAxioms
checks are unchanged. Printed types may elide proof terms, deep subterms, or
terms beyond the pretty-printer step limit; display elision is not a weaker check. -/
set_option pp.all false
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.proofs false
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 20
set_option pp.maxSteps 5000
set_option pp.maxSteps 1000000

open Lean Elab Command

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Insertion point inclusions audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "INSERTION_POINT_INCLUSIONS_AUDIT96 BEGIN"
  err.flush
  for name in [
    `ArithCoh.Faltings.RiemannRochConstruction.actualInsertionPointHasExt,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionPointInclusions
      `ArithCoh.Faltings.RiemannRochConstruction.actualEmbeddingH0_inclusion,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionPointInclusions
      `ArithCoh.Faltings.RiemannRochConstruction.actualComplexH0_inclusion_tmul,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionPointInclusions
      `ArithCoh.Faltings.RiemannRochConstruction.actualArithmeticPointH0_inclusion,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionPointInclusions
      `ArithCoh.Faltings.RiemannRochConstruction.actualEmbeddingH1_inclusion,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionPointInclusions
      `ArithCoh.Faltings.RiemannRochConstruction.actualComplexH1_inclusion_tmul,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionPointInclusions
      `ArithCoh.Faltings.RiemannRochConstruction.actualArithmeticPointH1_inclusion] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original insertion point inclusions declaration: {name}"
    err.putStrLn s!"INSERTION_POINT_INCLUSIONS_AUDIT96 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"INSERTION_POINT_INCLUSIONS_AUDIT96 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"INSERTION_POINT_INCLUSIONS_AUDIT96 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original insertion point inclusions declaration {name}: {axioms}"
    err.putStrLn s!"INSERTION_POINT_INCLUSIONS_AUDIT96 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "INSERTION_POINT_INCLUSIONS_AUDIT96 COMPLETE ALL 7 DECLARATIONS"
  err.flush
