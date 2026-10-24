import FaltingsOriginalClosedH0SingleUnit
import FaltingsOriginalClosedH0SectionsReadback
import FaltingsOriginalReceivingQuotientSection
import FaltingsOriginalReceivingQuotientSectionApplication
import FaltingsOriginalReceivingQuotientH0
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/- One new current plain importing real mixed-union audit of all 34 explicitly
named original declarations across the five exact selected owners: 10/12/9/2/1.
This includes 14 named local instances, four private abbreviations, four private
helper definitions, and twelve private theorems. Anonymous instances are covered
transitively wherever reached; no anonymous/generated name is guessed. Local
syntax macros and the anonymous local tactic elaborator have no separately
written declaration identifier. The inline MetaM code is retained unchanged in
its original owner; these sources contain no named top-level MetaM helper defs.

The original sources are unchanged. Exact source hashes and declaration lines
are recorded in this packet's manifest. Whole-source primary checks and the current478 importing audit passed, with
exact receipt, artifact and fatal-gate bindings. This is not final connecting-square
acceptance.
No historical acceptance is asserted and no archive was opened.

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
    throwError "Receiving quotient chain audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "RECEIVING_QUOTIENT_CHAIN_AUDIT109 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsOriginalClosedH0SingleUnit
      `ArithCoh.Faltings.RiemannRochConstruction.originalH0L,
    Lean.mkPrivateNameCore `FaltingsOriginalClosedH0SingleUnit
      `ArithCoh.Faltings.RiemannRochConstruction.originalH0R,
    `ArithCoh.Faltings.RiemannRochConstruction.originalH0DerivedX,
    `ArithCoh.Faltings.RiemannRochConstruction.originalH0DerivedY,
    `ArithCoh.Faltings.RiemannRochConstruction.originalH0PullLimits,
    `ArithCoh.Faltings.RiemannRochConstruction.originalH0PullAdditive,
    `ArithCoh.Faltings.RiemannRochConstruction.originalH0PushLimits,
    `ArithCoh.Faltings.RiemannRochConstruction.originalH0PushAdditive,
    `ArithCoh.Faltings.RiemannRochConstruction.originalH0PushColimits,
    Lean.mkPrivateNameCore `FaltingsOriginalClosedH0SingleUnit
      `ArithCoh.Faltings.RiemannRochConstruction.actualOriginalH0Adjunction_singleUnit,
    Lean.mkPrivateNameCore `FaltingsOriginalClosedH0SectionsReadback
      `ArithCoh.Faltings.RiemannRochConstruction.originalReadbackH0L,
    Lean.mkPrivateNameCore `FaltingsOriginalClosedH0SectionsReadback
      `ArithCoh.Faltings.RiemannRochConstruction.originalReadbackH0R,
    `ArithCoh.Faltings.RiemannRochConstruction.originalReadbackH0DerivedX,
    `ArithCoh.Faltings.RiemannRochConstruction.originalReadbackH0DerivedY,
    `ArithCoh.Faltings.RiemannRochConstruction.originalReadbackH0PullLimits,
    `ArithCoh.Faltings.RiemannRochConstruction.originalReadbackH0PullAdditive,
    `ArithCoh.Faltings.RiemannRochConstruction.originalReadbackH0PushLimits,
    `ArithCoh.Faltings.RiemannRochConstruction.originalReadbackH0PushAdditive,
    `ArithCoh.Faltings.RiemannRochConstruction.originalReadbackH0PushColimits,
    Lean.mkPrivateNameCore `FaltingsOriginalClosedH0SectionsReadback
      `ArithCoh.Faltings.RiemannRochConstruction.actualOriginalQuotientH0Adjunction_mk₀,
    Lean.mkPrivateNameCore `FaltingsOriginalClosedH0SectionsReadback
      `ArithCoh.Faltings.RiemannRochConstruction.actualOriginalQuotientFreeYoneda_section,
    Lean.mkPrivateNameCore `FaltingsOriginalClosedH0SectionsReadback
      `ArithCoh.Faltings.RiemannRochConstruction.actualOriginalQuotientClosedH0_sections,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSection
      `ArithCoh.Faltings.RiemannRochConstruction.diagnosticOriginalCoefficientUnit,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSection
      `ArithCoh.Faltings.RiemannRochConstruction.diagnosticOriginalCompUnit,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSection
      `ArithCoh.Faltings.RiemannRochConstruction.diagnosticOriginalCompHom,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSection
      `ArithCoh.Faltings.RiemannRochConstruction.originalReceivingPushforward_comp,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSection
      `ArithCoh.Faltings.RiemannRochConstruction.originalPullbackCompCongr_unit_top,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSection
      `ArithCoh.Faltings.RiemannRochConstruction.originalQuotientUnitCoefficientComponent,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSection
      `ArithCoh.Faltings.RiemannRochConstruction.originalQuotientUnitPushforwardComponent,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSection
      `ArithCoh.Faltings.RiemannRochConstruction.originalQuotientUnitPullbackComponent,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSection
      `ArithCoh.Faltings.RiemannRochConstruction.originalQuotientUnitInferred,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSectionApplication
      `ArithCoh.Faltings.RiemannRochConstruction.originalReceivingPushforward_global,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientSectionApplication
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientSection,
    Lean.mkPrivateNameCore `FaltingsOriginalReceivingQuotientH0
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingQuotientH0] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original receiving quotient chain declaration: {name}"
    err.putStrLn s!"RECEIVING_QUOTIENT_CHAIN_AUDIT109 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"RECEIVING_QUOTIENT_CHAIN_AUDIT109 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"RECEIVING_QUOTIENT_CHAIN_AUDIT109 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original receiving quotient chain declaration {name}: {axioms}"
    err.putStrLn s!"RECEIVING_QUOTIENT_CHAIN_AUDIT109 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "RECEIVING_QUOTIENT_CHAIN_AUDIT109 COMPLETE ALL 34 DECLARATIONS"
  err.flush
