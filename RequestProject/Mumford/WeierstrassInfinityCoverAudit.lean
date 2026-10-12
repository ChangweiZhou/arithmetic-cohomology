import RequestProject.Mumford.WeierstrassInfinityCover

/-!
Focused kernel proof-audit of the ORIGINAL Y-chart principal-open cover.

The new polynomial Bezout certificate is the precise geometry behind
D(z) ∪ D(G_z) = Spec(R[x,z]/G), over arbitrary commutative R.

These are requests for the pinned Lean 4.28/Mathlib kernel to verify
the declarations; creating this file does not count as verification.
-/

#print axioms ArithCoh.Mumford.WeierstrassChart.infinityEquationH
#print axioms ArithCoh.Mumford.WeierstrassChart.infinityUnitSlope
#print axioms ArithCoh.Mumford.WeierstrassChart.infinityDerivativeQ
#print axioms ArithCoh.Mumford.WeierstrassChart.infinityCubicCorrection
#print axioms ArithCoh.Mumford.WeierstrassChart.infinityUnitPolynomial
#print axioms ArithCoh.Mumford.WeierstrassChart.infinityEquation_quotient_zero
#print axioms ArithCoh.Mumford.WeierstrassChart.infinityPartialZ_eq
#print axioms ArithCoh.Mumford.WeierstrassChart.infinity_cover_bezout
#print axioms ArithCoh.Mumford.WeierstrassChart.infinity_cover_ideal

#print axioms ArithCoh.Mumford.WeierstrassChart.infinity_prime_in_z_or_derivative_open
#print axioms ArithCoh.Mumford.WeierstrassChart.infinity_principal_open_cover
