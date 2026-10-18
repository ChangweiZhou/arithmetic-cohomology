import RequestProject.Faltings.Calculus.ForwardVerticalTensorKernel

/-!
# Focused Faltings §2: vertical affine tensor / original stalk kernel audit
No root import, full build or GitHub Actions needed. This is only
an audit DRIVER: the pinned Lean compiler/kernel must still run.
-/

#check ArithCoh.Faltings.Calculus.originalAffineVerticalTensor_ker
#check ArithCoh.Faltings.Calculus.originalAffineVerticalTensor_ker_of_fibreEquiv
#check ArithCoh.Faltings.Calculus.numberFieldVerticalTensor_ker
#check ArithCoh.Faltings.Calculus.numberFieldVerticalTensor_isArtinian

#print axioms ArithCoh.Faltings.Calculus.originalAffineVerticalTensor_ker
#print axioms ArithCoh.Faltings.Calculus.originalAffineVerticalTensor_ker_of_fibreEquiv
#print axioms ArithCoh.Faltings.Calculus.numberFieldVerticalTensor_ker
#print axioms ArithCoh.Faltings.Calculus.numberFieldVerticalTensor_isArtinian
