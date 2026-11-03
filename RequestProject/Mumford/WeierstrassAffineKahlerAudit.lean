import RequestProject.Mumford.WeierstrassAffineKahler

/-!
CP1: actual smooth affine Weierstrass Kahler differentials.
The partials and residue map are tied to the ORIGINAL polynomial
quotient, not a freely declared differential module. This checks
Lean transitive axioms only if the file and imports compile; no
global Hodge determinant or Mumford normalization is asserted.
-/

#print axioms ArithCoh.Mumford.WeierstrassChart.affineEquation
#print axioms ArithCoh.Mumford.WeierstrassChart.affineEquation_pderiv_x
#print axioms ArithCoh.Mumford.WeierstrassChart.affineEquation_pderiv_y
#print axioms ArithCoh.Mumford.WeierstrassChart.affine_partial_x
#print axioms ArithCoh.Mumford.WeierstrassChart.affine_partial_y
#print axioms ArithCoh.Mumford.WeierstrassChart.invariantDifferential
#print axioms ArithCoh.Mumford.WeierstrassChart.invariantDifferential_residue
#print axioms ArithCoh.Mumford.WeierstrassChart.invariantDifferential_unique
#print axioms ArithCoh.Mumford.WeierstrassChart.dx_eq_partial_smul_invariant
#print axioms ArithCoh.Mumford.WeierstrassChart.dy_eq_partial_smul_invariant
#print axioms ArithCoh.Mumford.WeierstrassChart.weierstrassDifferential
#print axioms ArithCoh.Mumford.WeierstrassChart.jacobian_smul_weierstrassDifferential
#print axioms ArithCoh.Mumford.WeierstrassChart.horizontal_smul_weierstrassDifferential
