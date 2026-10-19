import RequestProject.Archimedean.ThetaFamily.GraphSliceKernel

/-! Complete endpoint types, standard-axiom reports, and the literal iso
definition. Small map/action definitions display the original g/b origins.
Implicit proof elaborations are not expanded with pp.explicit. -/

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceIdealIso
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceIdealIso

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceIdealIso_one_tmul
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceIdealIso_one_tmul

#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceIdealIso
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphQuotient
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSlice
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.pointEvaluation
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterAlgebra
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterQuotientAlgebra
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterQuotientTower
