import RequestProject.Deligne.MonogenicDeriv
import RequestProject.Deligne.MonogenicEta

/-! Axiom audit for Deligne MG4 (worker D): the polynomial identity of a monogenic cover,
`Θ = Tr(·/∂F₀)` literally, and `Θ` against the Weierstrass invariant differential. -/

open ArithCoh.Deligne ArithCoh.Deligne.Mgc

#print axioms coeff_comp_C_mul_X
#print axioms MonoData.rho0_mk
#print axioms MonoData.subst_F0
#print axioms MonoData.rho0_derivative
#print axioms MonoData.theta_trace0
#print axioms coeffXi_eq_theta
#print axioms wRes_eq_theta
