import RequestProject.Archimedean.ThetaFamily.OriginalFixedFactorInclusionCoherence

/-! Source-only audit preparation. No audit output or new proof acceptance is claimed.
The six complete public types and their axiom reports must be inspected without elision. -/

set_option pp.explicit false
set_option pp.universes false
set_option pp.fullNames true
set_option pp.funBinderTypes true
set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.fixedFactorRestriction_inclusion
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.fixedFactorRestriction_inclusion

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.fixedFactorPullbackComp_inclusion
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.fixedFactorPullbackComp_inclusion

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.fixedFactorPullbackComp_inv_inclusion
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.fixedFactorPullbackComp_inv_inclusion

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.fixedFactorPullbackCongr_inclusion
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.fixedFactorPullbackCongr_inclusion

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.fixedFactorPullbackMap_inclusion
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.fixedFactorPullbackMap_inclusion

#check @ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.fixedFactorRestrictIso_inclusion
#print axioms ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct.fixedFactorRestrictIso_inclusion
