import RequestProject.Archimedean.ThetaFamily.GraphSliceIdealPullback

/-! Complete actual-Spec endpoint types, standard-axiom reports, and the
literal iso definition. Small maps retain the original g and b origins. -/

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceIdealPullbackIso
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceIdealPullbackIso

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceIdealPullbackIso_inclusion
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceIdealPullbackIso_inclusion

#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceIdealPullbackIso
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphQuotient
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSlice
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.pointEvaluation
