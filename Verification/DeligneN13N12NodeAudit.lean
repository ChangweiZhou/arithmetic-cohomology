import RequestProject.Deligne.Noether.N12NodeLocal

/-! Axiom audit for N13 (node geometry: `Y² = Z² = −1`, `Y·Z = 1`, local length at a node, fibre
multiplicities, component matrix) and N12 (local: bidegree `(j−1, g−j)`, DRR quadratic term,
`c_j = 1` from the order formula; global: the Δ₀ step). -/

open ArithCoh.Deligne.Noether

#print axioms node_localIntersection_eq_one
#print axioms node_fibreMultiplicity
#print axioms node_selfIntersection
#print axioms node_geometry_of_local
#print axioms nodeMatrix_unique
#print axioms nodeMatrix_reachable
#print axioms nodeMatrix_radical
#print axioms node_spin_bidegree
#print axioms node_spin_quadratic
#print axioms boundaryCoeff_sep_eq_one
#print axioms boundaryCoeff_zero_eq_one
