import RequestProject.FaltingsTalk.OmegaChange

/-! Axiom audit for Faltings talk §2, M1: conventions and variation rules under a change of
area density (density ratio, Green potential, Green function, residue metric on ω, point
intersections, degree-0 invariance, and the talk's rule as written). -/

open ArithCoh.FaltingsTalk

#check @DensityPoisson
#check @normalizedLogPotential_change
#check @talkGreenRule_forces_equal_density
#check @residueNorm_change

#print axioms densityRatio_chart
#print axioms densityRatio_continuous
#print axioms densityRatio_measure
#print axioms densityRatio_integral
#print axioms densityRatio_faltingsLaplacian
#print axioms densityRatio_laplacian_pairing
#print axioms logAreaResidual_ratio
#print axioms normalizedLogPotential_change_aux
#print axioms normalizedLogPotential_change
#print axioms logRegularPart_change
#print axioms re_normalizedLogPotential_change
#print axioms logGreen_change
#print axioms pointPairSum_change
#print axioms archKernel_change
#print axioms archSelf_degreeZero_invariant
#print axioms pointNhdsNE_neBot
#print axioms talkGreenRule_forces_equal_density
#print axioms talk_logGreen_of_normalized
#print axioms residueNorm_change
#print axioms logNormDz_change
#print axioms frameCoefficient_ne_zero
#print axioms frameLogNorm_change
#print axioms actualRRPrimeGreenIntersection_change
