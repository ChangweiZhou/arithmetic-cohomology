import FaltingsRROriginalQuotientCoefficientUnitComposite02Check
import FaltingsRROriginalQuotientMateUnitSectionCheck
import FaltingsRROriginalModelDeterminantPointComparison
import FaltingsRROriginalProductContraction
import FaltingsRRActualCompatibleArithmeticRow
import FaltingsOriginalRestrictionCanonicalPointFrames
import Lean

/- Checked current464 ordinary importing audit. It refers to each exact named and
private mathematical declaration in the selected original coefficient-unit owner
and original quotient-mate consumer, in the actual model/product/row/frames union.
No proof is restated or replaced, and no historical acceptance is inherited.

The exact #check commands elaborate the full declaration types. Display is
bounded only: proof terms, deep subterms, or terms past 5000 pretty-printer steps
may be omitted. Ordinary kernel checking and fatal transitive standard-axiom
checks remain mandatory for every declaration. -/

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
    throwError "Quotient coefficient/mate audit requires ordinary kernel checking"
  let err ← IO.getStderr
  err.putStrLn "QUOTIENT_COEFFICIENT_MATE_AUDIT105 BEGIN"
  err.flush
  for name in [
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
      `ArithCoh.Faltings.RiemannRochConstruction.originalModuleIso_inv_hom_top,
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupportPullbackComp_cancel_unit,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupport_comp_unit_component,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplex_comp_unit_component,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupport_coefficient_Iso_app,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupport_pullbackIso_hom_factor,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
      `ArithCoh.Faltings.RiemannRochConstruction.originalModulesNatTrans_three_app,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupportTripleAppWitness,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupportFactorWitness,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
      `ArithCoh.Faltings.RiemannRochConstruction.originalModulesHom_three_apply,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupport_coefficient_factor_component,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
      `ArithCoh.Faltings.RiemannRochConstruction.pullbackCongr_unit_top,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientCoefficientUnitComposite02Check
      `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupport_congr_unit_component,
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexSupportCoefficientIso_unit,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientMateUnitSectionCheck
      `ArithCoh.Faltings.RiemannRochConstruction.originalPullbackUnit_naturality_top,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientMateUnitSectionCheck
      `ArithCoh.Faltings.RiemannRochConstruction.originalPullbackCounit_unit_top,
    Lean.mkPrivateNameCore `FaltingsRROriginalQuotientMateUnitSectionCheck
      `ArithCoh.Faltings.RiemannRochConstruction.originalPullbackMate_top,
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalQuotientSheafMap_unit_section] do
    unless (← Lean.getEnv).contains name do
      throwError "Missing exact original quotient coefficient/mate declaration: {name}"
    err.putStrLn s!"QUOTIENT_COEFFICIENT_MATE_AUDIT105 TYPE_BEGIN {name}"
    err.flush
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    err.putStrLn s!"QUOTIENT_COEFFICIENT_MATE_AUDIT105 TYPE_RETURNED {name}"
    err.flush
    err.putStrLn s!"QUOTIENT_COEFFICIENT_MATE_AUDIT105 AXIOMS_BEGIN {name}"
    err.flush
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in original quotient coefficient/mate declaration {name}: {axioms}"
    err.putStrLn s!"QUOTIENT_COEFFICIENT_MATE_AUDIT105 FATAL_GATE_PASSED {name}"
    err.flush
  err.putStrLn "QUOTIENT_COEFFICIENT_MATE_AUDIT105 COMPLETE ALL 18 DECLARATIONS"
  err.flush
