import RequestProject.Deligne.FRR.LambdaH1Omega
import RequestProject.Deligne.FRR.LambdaH1OmegaSq
import RequestProject.Deligne.FRR.LambdaLine

/-! Axiom audit for § Lambda (worker wF3): λ(RΓ(ω̂)) = det H⁰ from the named input
`RelativeDualityTrace`; H¹(X, ω^{⊗2}) = 0 from the named inputs `FrrLambdaTopBaseChange`,
`FrrLambdaFibreH1Vanishing`. The named inputs are `Prop`s (definitions), not axioms. -/

open ArithCoh.Deligne.FRR

#print axioms frrLambda_torsionIdeal_eq_top
#print axioms frrLambda_torsionFractional_eq_one
#print axioms frrLambda_rank_eq_one
#print axioms frrLambda_genCoord_ne_zero
#print axioms frrLambda_detIdeal_of_equiv
#print axioms frrLambda_rank_eq_zero
#print axioms frrLambda_detIdeal_of_subsingleton
#print axioms frrLambdaFrac_ofBasis_of_equiv
#print axioms frrLambdaFrac_ofBasis_of_subsingleton
#print axioms frrLambda_lattice_of_h1Equiv
#print axioms frrLambda_lattice_of_h1Subsingleton
#print axioms frrLambdaTrace_bijective
#print axioms frrLambdaH1OmegaEquiv
#print axioms frrLambdaH1Equiv
#print axioms frrLambdaH1Equiv_symm_one_trace
#print axioms frrLambda_omega_lattice
#print axioms frrLambda_subsingleton_of_forall_maximal
#print axioms frrLambda_h1_subsingleton
#print axioms frrLambda_h1_subsingleton_of_rankOne
#print axioms frrLambda_omegaSq_lattice
#print axioms frrLambda_line_eq_reframe
#print axioms frrLambda_degree_eq_rescaled
