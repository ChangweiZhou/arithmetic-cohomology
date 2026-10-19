import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalPhysicalTransition

/-! Source-only full-type and axiom audit. Imports are source-bound accepted owners.
Run only after a separate exact gate handoff. This file itself is not yet checked. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.universes true
set_option pp.fullNames true
set_option pp.maxSteps 1000000

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDivisor_physicalOverlap
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDivisor_physicalOverlap

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.exists_originalGlobalDivisor_logarithmicTransition
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.exists_originalGlobalDivisor_logarithmicTransition
