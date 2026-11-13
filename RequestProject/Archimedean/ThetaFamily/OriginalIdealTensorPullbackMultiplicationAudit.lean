import RequestProject.Archimedean.ThetaFamily.OriginalIdealTensorPullbackMultiplication

/-! One complete consumer endpoint and its axiom report. The three supporting
API types and three small definitions expose the original tensor, ideal
inclusion, adjunction unit, and scheme-map scalar origins. No long proof is printed. -/

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true

#check @ArithCoh.Archimedean.ThetaFamily.originalIdealTensorPullback_multiplication
#print axioms ArithCoh.Archimedean.ThetaFamily.originalIdealTensorPullback_multiplication

#check @ArithCoh.Archimedean.OriginalTensorPullbackNormalization.originalTensorPullbackIso_unit_tmul
#check @ArithCoh.Archimedean.OriginalTensorPullbackNormalization.pullbackUnit_naturality
#check @ArithCoh.Archimedean.ThetaFamily.originalIdealTensorKernelMap_inclusion

#print ArithCoh.Archimedean.ThetaFamily.originalIdealTensorKernelMap
#print ArithCoh.RelativeCanonical.pullbackUnitIso
#print ArithCoh.RelativeCanonical.structureSheafMap
