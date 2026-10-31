import RequestProject.Deligne.Noether.NodeODPBranches

/-! Axiom audit for N13L: `gr_𝔪 A ≅ κ[X,Y]` and `ℓ(A/𝔪^n) = n(n+1)/2` for a 2-dimensional
regular local domain; local length 1 and the node presentation at an ordinary double point. -/

open ArithCoh.Deligne.Noether

#print axioms submoduleOrderIsoOfSurjective
#print axioms length_compHom_of_surjective
#print axioms map_maximalIdeal_of_surjective
#print axioms comap_maximalIdeal_pow
#print axioms length_quot_maximalIdeal_pow_of_surjective
#print axioms isDomain_of_maximalIdeal_span_singleton
#print axioms pow_succ_le_span_mul_sup
#print axioms exists_form_of_mem_pow
#print axioms mem_pow_of_mul_mem_pow_succ
#print axioms coeff_mem_of_form_mem_pow_succ
#print axioms one_le_of_two_le_add_one
#print axioms quot_cancel_of_regular2
#print axioms exists_regular2_params
#print axioms monomial_mem_pow
#print axioms formMap
#print axioms formMap_mk
#print axioms length_pow_succ
#print axioms length_quot_pow
#print axioms OrdinaryDoublePointLocal
#print axioms exists_pair_of_notMem_sq
#print axioms node_presentation_of_odp
#print axioms eq_of_le_of_height_eq_one
#print axioms exists_mul_of_mem_two_primes
#print axioms node_localLength_of_odp
