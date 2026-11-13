import RequestProject.Archimedean.ThetaFamily.GraphSliceAlgebra

/-! Full public-type and axiom audit for the literal A/R/Complex/g/b graph slice.
The long constructed equivalence proof is intentionally not printed. -/

set_option pp.explicit true
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphQuotient
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphQuotient

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphQuotient_tmul
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphQuotient_tmul

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphQuotient_surjective
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphQuotient_surjective

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSlice
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSlice

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSlice_tmul
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSlice_tmul

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.pointEvaluation
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.pointEvaluation

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.pointEvaluation_comp_graphSlice
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.pointEvaluation_comp_graphSlice

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterAlgebra
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterAlgebra

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterSMul
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterSMul

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterModule
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterModule

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterBaseTower
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterBaseTower

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterQuotientAlgebra
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterQuotientAlgebra

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterQuotientTower
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterQuotientTower

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceBaseChangeAlgebraEquiv
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceBaseChangeAlgebraEquiv

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceBaseChangeAlgebraEquiv_tmul
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceBaseChangeAlgebraEquiv_tmul

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceBaseChangeAlgebraEquiv_tmul_tmul
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceBaseChangeAlgebraEquiv_tmul_tmul

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceBaseChangeAlgebraEquiv_symm_apply
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceBaseChangeAlgebraEquiv_symm_apply

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphQuotientBaseChangeAlgebraEquiv
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphQuotientBaseChangeAlgebraEquiv

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphQuotientBaseChangeAlgebraEquiv_tmul
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphQuotientBaseChangeAlgebraEquiv_tmul

#check @ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceBaseChangeAlgebraEquiv_square
#print axioms ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSliceBaseChangeAlgebraEquiv_square

-- Small map and scalar-origin definitions; no long equivalence proof dump.
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphQuotient
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphSlice
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.pointEvaluation
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterAlgebra
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterSMul
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterModule
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterBaseTower
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterQuotientAlgebra
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphParameterQuotientTower
#print ArithCoh.Archimedean.ThetaFamily.GraphSlice.graphQuotientBaseChangeAlgebraEquiv
