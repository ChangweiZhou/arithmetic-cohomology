import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalTransitionEvaluation

/-! Source-only full-type and axiom audit. Imports are source-bound accepted owners.
Run only after a separate exact gate handoff. This file itself is not yet checked. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.universes true
set_option pp.fullNames true
set_option pp.maxSteps 1000000

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDivisorTransitionValue
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDivisorTransitionValue
#print ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDivisorTransitionValue

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDivisorTransitionValue_eq_ratio
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDivisorTransitionValue_eq_ratio

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDivisorTransitionValue_eq_exp
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDivisorTransitionValue_eq_exp
