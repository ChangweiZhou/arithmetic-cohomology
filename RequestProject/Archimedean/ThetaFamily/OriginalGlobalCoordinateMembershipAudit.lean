import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalOuterMembership
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalCoordinate

/-! Source-only full-type and axiom audit. Imports are source-bound accepted owners.
Run only after a separate exact gate handoff. This file itself is not yet checked. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.universes true
set_option pp.fullNames true
set_option pp.maxSteps 1000000

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterOpen_mem_iff
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterOpen_mem_iff

#check @ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterOpen_range_subset_of_ne
#print axioms ArithCoh.Archimedean.ThetaFamily.originalGlobalDivisorOuterOpen_range_subset_of_ne

#check @ArithCoh.Archimedean.ThetaFamily.movingDivisorOuterOpen_range_subset_globalDivisorOuterOpen
#print axioms ArithCoh.Archimedean.ThetaFamily.movingDivisorOuterOpen_range_subset_globalDivisorOuterOpen

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDivisorCoordinate
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDivisorCoordinate
#print ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDivisorCoordinate

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDivisorCoordinate_mul_fixedEquation
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.originalGlobalDivisorCoordinate_mul_fixedEquation
