import RequestProject.FaltingsTalk.OmegaFirstVariation

/-! Axiom audit for Faltings talk §2, M3: the twisted extension of the repo's Arakelov pairing,
the Dirichlet energy, the change of `ω²` from `μ_can` to `ν` (a MAXIMUM at `μ_can`, with
equality iff `ν = μ_can`), the first variation, and the existence of density families. -/

open ArithCoh.FaltingsTalk

#check @twistPair
#check @omegaSq
#check @omegaSq_change
#check @omegaSq_le
#check @omegaSq_eq_iff
#check @omegaSq_hasDerivAt
#check @firstVariation_eq_zero_iff

#print axioms twistPair_zero
#print axioms twistEnergy_comm
#print axioms twistPair_symm
#print axioms canonPair_fibre
#print axioms canonMeasure_real_univ
#print axioms twistPair_const
#print axioms dirichletEnergy_eq
#print axioms dirichletEnergy_nonneg
#print axioms dirichletEnergy_eq_zero_iff
#print axioms poissonPairing
#print axioms dirichletEnergy_poisson
#print axioms faltingsLaplacian_smul
#print axioms omegaTwist_metric
#print axioms omegaHat_fibre
#print axioms omegaTwist_mean
#print axioms omegaTwist_energy
#print axioms omegaSq_change
#print axioms omegaSq_le
#print axioms omegaSq_eq_iff
#print axioms placeEnergy_add_smul
#print axioms omegaSq_hasDerivAt
#print axioms firstVariation_eq_zero_iff
#print axioms omegaSq_hasDerivAt_exists
#print axioms densityOfPotential
#print axioms densityOfPotential_ratio
#print axioms densityOfPotential_poisson
#print axioms exists_potential_family
