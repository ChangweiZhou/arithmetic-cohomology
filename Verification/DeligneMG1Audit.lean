import RequestProject.Deligne.MonogenicOmega

/-! Axiom audit for Deligne MG1 (worker D): monogenic covers of `ℙ¹_R` as `P1Cover`s, Euler's
dual basis, and `OmegaData` with `Θ = Tr(·/∂F₀)`. -/

open ArithCoh.Deligne ArithCoh.Deligne.Mgc ArithCoh.Deligne.Mgc.MonoData

#print axioms pb_repr_mk
#print axioms ell_pow_mul_eps
#print axioms delta_eps
#print axioms delta_bijective
#print axioms pb_repr_map
#print axioms MonoData.cover
#print axioms MonoData.repr_rho0
#print axioms MonoData.repr_rho1
#print axioms MonoData.theta_frame
#print axioms MonoData.theta_chart0
#print axioms MonoData.theta_chart1
#print axioms MonoData.omega
#print axioms MonoData.rr12Mono
#print axioms MonoData.thetaMono
