import RequestProject.Deligne.Noether.NodeMultiplicity

/-! Axiom audit for N13NG: the FaltingsModuliNodeGeometry inputs on our side (stalk bridge,
singular meeting points, unique node, meeting number log q_v, multiplicity one). -/

open ArithCoh.Deligne.Noether

#print axioms pushout_ker_of_surjective
#print axioms ker_localized_of_surjective
#print axioms stalkMap_ker_of_appLE
#print axioms appLE_surjective_of_eq
#print axioms fiberι_appLE_ker
#print axioms fiber_chart_eq
#print axioms fiberι_stalkMap_ker
#print axioms map_maximal_eq_span_of_isUnit
#print axioms mem_ker_fromSpecResidueField_app
#print axioms fiber_stalk_bridge
#print axioms isDomain_of_regular_dim_le_one
#print axioms not_regular_of_two_primes
#print axioms meet_dim_two_isClosed
#print axioms nodePi
#print axioms nodePi_ne_zero
#print axioms nodePi_mem
#print axioms natCard_residue_eq_of_surjective
#print axioms residue_card_eq_pow
#print axioms fibreBasePoint
#print axioms fibreSingularSet
#print axioms fibreNodeCount
#print axioms meet_mem_fibreSingularSet
#print axioms meet_fibre_point
#print axioms meet_nonempty
#print axioms meet_residue_log
#print axioms meet_unique_of_nodeCount
#print axioms node_meet_sum_eq_log
#print axioms span_eq_maximalIdeal_of_reduced
#print axioms component_maximalIdeal_eq_span
