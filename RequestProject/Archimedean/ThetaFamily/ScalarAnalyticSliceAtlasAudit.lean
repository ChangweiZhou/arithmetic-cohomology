import RequestProject.Archimedean.ThetaFamily.ScalarAnalyticFibreSections

/- Display-only supplement for two existing slice endpoints. No proof-body printing. -/
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true
set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
open scoped ContDiff

#check @ArithCoh.Archimedean.ThetaFamily.ScalarAnalyticFibreSections.originalCurveSlice_contMDiff
#print axioms ArithCoh.Archimedean.ThetaFamily.ScalarAnalyticFibreSections.originalCurveSlice_contMDiff

#check @ArithCoh.Archimedean.ThetaFamily.ScalarAnalyticFibreSections.originalCurveSlice_preserves
#print axioms ArithCoh.Archimedean.ThetaFamily.ScalarAnalyticFibreSections.originalCurveSlice_preserves

