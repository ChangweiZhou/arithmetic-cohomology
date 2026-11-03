import RequestProject.Mumford.WeierstrassDoubleLocalization

/-!
CP1 double-localization geometric source audit.

Only if the pinned Lean compiler accepts all imported modules can the
following declarations be reported as kernel verified. In particular,
a source file containing #print axioms is not itself verification.
-/

#print axioms ArithCoh.Mumford.WeierstrassChart.doubleLocalizationEquiv
#print axioms ArithCoh.Mumford.WeierstrassChart.doubleLocalizationEquiv_original
#print axioms ArithCoh.Mumford.WeierstrassChart.doubleLocalizationEquiv_x
#print axioms ArithCoh.Mumford.WeierstrassChart.doubleLocalizationEquiv_Gz
#print axioms ArithCoh.Mumford.WeierstrassChart.originalInfinityFrameOnDerivativeThenZ
#print axioms ArithCoh.Mumford.WeierstrassChart.originalInfinityFrameOnDerivativeThenZ_dx
#print axioms ArithCoh.Mumford.WeierstrassChart.affineHodgeOnDerivativeThenZ
#print axioms ArithCoh.Mumford.WeierstrassChart.affineHodgeOnDerivativeThenZ_dx
#print axioms ArithCoh.Mumford.WeierstrassChart.derivativeThenZ_Gz_mul_inv
#print axioms ArithCoh.Mumford.WeierstrassChart.affineHodge_eq_originalInfinityFrame
