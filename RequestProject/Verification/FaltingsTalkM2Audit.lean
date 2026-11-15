import RequestProject.FaltingsTalk.OmegaCurvature

/-! Axiom audit for Faltings talk §2, M2: the density ratio as a smooth scalar, solvability of
the talk's Poisson equation for any two densities, and the curvature
`c₁(ω, ‖·‖_{A'}) = 2g μ_can − 2 μ_{A'}/V'` of the residue metric of a general density. -/

open ArithCoh.FaltingsTalk

#check @omegaResidue_curvature
#check @densityPoisson_exists

#print axioms densityRatioScalar
#print axioms densityRatioScalar_apply
#print axioms densityPoisson_exists
#print axioms omegaResidue_curvature
