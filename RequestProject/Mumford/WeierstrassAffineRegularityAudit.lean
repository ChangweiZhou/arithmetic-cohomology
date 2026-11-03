import RequestProject.Mumford.WeierstrassAffineRegularity

/-! Focused axiom inventory for a substantive CP1 geometric input:
the ACTUAL Weierstrass polynomial is monic in x, hence regular;
therefore the intrinsic smooth-affine differential needs no separate
regular-equation assumption. Running this is not a kernel receipt
until Lean reports successful compilation and expected axioms. -/

#print axioms ArithCoh.Mumford.WeierstrassChart.affineEquation_xPoly
#print axioms ArithCoh.Mumford.WeierstrassChart.affineEquation_monic
#print axioms ArithCoh.Mumford.WeierstrassChart.affineEquation_regular
#print axioms ArithCoh.Mumford.WeierstrassChart.smoothAffineWeierstrassDifferential
#print axioms ArithCoh.Mumford.WeierstrassChart.smoothAffineDifferentialFrame
#print axioms ArithCoh.Mumford.WeierstrassChart.smoothAffineDifferentialFrame_one
#print axioms ArithCoh.Mumford.WeierstrassChart.smoothAffineDifferentialFrame_bijective
#print axioms ArithCoh.Mumford.WeierstrassChart.jacobian_smul_smoothAffineWeierstrassDifferential
#print axioms ArithCoh.Mumford.WeierstrassChart.horizontal_smul_smoothAffineWeierstrassDifferential
