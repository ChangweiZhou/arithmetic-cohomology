import RequestProject.Archimedean.ThetaFamily.OrderedGraphAffineSlice

/-! Complete types and axiom reports for the six literal affine slice
endpoints. Only the two scalar-origin instances and sliceSpec are printed. -/

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true

#check @ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceCurveSectionAlgebra
#print axioms ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceCurveSectionAlgebra

#check @ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceParameterSectionAlgebra
#print axioms ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceParameterSectionAlgebra

#check @ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceSpec
#print axioms ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceSpec

#check @ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceSpec_first
#print axioms ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceSpec_first

#check @ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceSpec_parameter
#print axioms ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceSpec_parameter

#check @ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceSpec_toOrderedTotal
#print axioms ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceSpec_toOrderedTotal

#print ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceCurveSectionAlgebra
#print ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceParameterSectionAlgebra
#print ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart.sliceSpec
