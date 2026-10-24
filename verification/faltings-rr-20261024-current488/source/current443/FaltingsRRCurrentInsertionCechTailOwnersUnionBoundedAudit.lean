import FaltingsRRActualInsertionArithmeticCech
import FaltingsRRActualInsertionEmbeddingCech
import FaltingsRRActualInsertionRectangleCech
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/-! Mandatory plain full-type/fatal audit of the three original same-identity
full-owner insertion-Cech successors, in the real current compatibility union.

The explicit list contains exactly all 15 private theorem declarations in the
preserved complete original owners: Arithmetic 3 general + 2 exact insertion
tails; Embedding 3 general + 1 exact insertion tail; Rectangle 4 general + 2
exact insertion tails. All five tail facts and all ten retained general facts
are audited under their original module/private namespace identities.

The full owners retain their original mathematical declarations and use the
current canonical ImageGenericRows input. This audit creates no replacement
owner family. The ordinary current443 importing audit passed. Each selected original
constant must exist; its full type is printed, and every transitive axiom
outside {propext, Classical.choice, Quot.sound} is fatal. Ordinary kernel
checking must be enabled. The successful importing run is recorded in the bound current443 evidence.

This compatibility audit alone does not establish the final horizontal
increment, a metric identification, or arithmetic Riemann--Roch. -/
set_option autoImplicit false
set_option Elab.async false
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
open Lean Elab Command

run_cmd do
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Ordinary kernel checking is required for the original insertion-Cech tail owners audit"
  let names : List Lean.Name := [
    -- FaltingsRRActualInsertionArithmeticCech: 3 general + 2 exact insertion tails.
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionArithmeticCech `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSheafCechIso_naturality,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionArithmeticCech `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH0_naturality,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionArithmeticCech `ArithCoh.Faltings.RiemannRochConstruction.arithmeticCechH1_naturality,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionArithmeticCech `ArithCoh.Faltings.RiemannRochConstruction.actualArithmeticCechH0_inclusion,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionArithmeticCech `ArithCoh.Faltings.RiemannRochConstruction.actualArithmeticCechH1_inclusion,
    -- FaltingsRRActualInsertionEmbeddingCech: 3 general + 1 exact insertion tail.
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionEmbeddingCech `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechIso_offDegree,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionEmbeddingCech `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechIso_naturality,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionEmbeddingCech `ArithCoh.Faltings.RiemannRochConstruction.arithmeticEmbeddingCechHomologyIso_naturality,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionEmbeddingCech `ArithCoh.Faltings.RiemannRochConstruction.actualEmbeddingCechHomologyIso_inclusion,
    -- FaltingsRRActualInsertionRectangleCech: 4 general + 2 exact insertion tails.
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionRectangleCech `ArithCoh.Faltings.RiemannRochConstruction.complexFibreSheafCechIso_naturality,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionRectangleCech `ArithCoh.Faltings.RiemannRochConstruction.originalCechTopValueTransport,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionRectangleCech `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH0_naturality,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionRectangleCech `ArithCoh.Faltings.RiemannRochConstruction.complexFibreCechH1_naturality,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionRectangleCech `ArithCoh.Faltings.RiemannRochConstruction.actualRectangleCechH0_inclusion,
    Lean.mkPrivateNameCore `FaltingsRRActualInsertionRectangleCech `ArithCoh.Faltings.RiemannRochConstruction.actualRectangleCechH1_inclusion]
  unless names.length == 15 do
    throwError "The original insertion-Cech tail owners audit must contain exactly 15 targets"
  let err ← IO.getStderr
  err.putStrLn "INSERTION_CECH_TAIL_OWNERS ALL 15 ORIGINAL TARGET GATES BEGIN"
  err.flush
  for name in names do
    unless (← Lean.getEnv).contains name do
      throwError "The exact original insertion-Cech declaration is missing: {name}"
    err.putStrLn s!"INSERTION_CECH_TAIL_OWNERS TYPE BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"INSERTION_CECH_TAIL_OWNERS TYPE RETURNED {name}"
    err.flush
    err.putStrLn s!"INSERTION_CECH_TAIL_OWNERS AXIOMS BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in the original insertion-Cech declaration {name}: {axioms}"
    err.putStrLn s!"INSERTION_CECH_TAIL_OWNERS AXIOMS RETURNED {name}"
    err.flush
  err.putStrLn "INSERTION_CECH_TAIL_OWNERS ALL 15 ORIGINAL TARGET GATES RETURNED; NO FINAL HORIZONTAL INCREMENT CLAIM"
  err.flush
