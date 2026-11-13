import RequestProject.Theta.Analytic.Holomorphic
import RequestProject.Theta.Analytic.Characteristic
import RequestProject.Theta.Analytic.Nonvanishing
import RequestProject.Theta.Analytic.GenusOne

/-! Axiom audit for milestone T1 (Riemann theta in g variables).
Not a `module`: `#print axioms` is not allowed in module files. -/

#print axioms ArithCoh.Theta.summable_thetaTerm
#print axioms ArithCoh.Theta.summable_norm_thetaTerm
#print axioms ArithCoh.Theta.summable_thetaTerm_uniformOn_compact
#print axioms ArithCoh.Theta.tendstoUniformlyOn_riemannTheta
#print axioms ArithCoh.Theta.exists_summable_bound
#print axioms ArithCoh.Theta.hasFDerivAt_riemannTheta
#print axioms ArithCoh.Theta.riemannTheta_differentiable
#print axioms ArithCoh.Theta.riemannTheta_continuous
#print axioms ArithCoh.Theta.riemannTheta_add_int
#print axioms ArithCoh.Theta.riemannTheta_add_period
#print axioms ArithCoh.Theta.riemannTheta_add_lattice
#print axioms ArithCoh.Theta.riemannTheta_neg
#print axioms ArithCoh.Theta.thetaChar_zero_zero
#print axioms ArithCoh.Theta.thetaChar_eq_shift
#print axioms ArithCoh.Theta.thetaChar_add_int_left
#print axioms ArithCoh.Theta.thetaChar_add_int_right
#print axioms ArithCoh.Theta.thetaChar_neg_half
#print axioms ArithCoh.Theta.HalfChar.theta_zero
#print axioms ArithCoh.Theta.HalfChar.theta_neg
#print axioms ArithCoh.Theta.HalfChar.theta_neg_of_even
#print axioms ArithCoh.Theta.HalfChar.theta_neg_of_odd
#print axioms ArithCoh.Theta.HalfChar.theta_zero_of_odd
#print axioms ArithCoh.Theta.HalfChar.odd_dot_iff
#print axioms ArithCoh.Theta.integral_thetaTerm_cube
#print axioms ArithCoh.Theta.integral_riemannTheta_cube
#print axioms ArithCoh.Theta.riemannTheta_ne_zero
#print axioms ArithCoh.Theta.riemannTheta_ne_zero_somewhere
#print axioms ArithCoh.Theta.riemannTheta_jacobiTheta₂
#print axioms ArithCoh.Theta.riemannTheta_fin_one
