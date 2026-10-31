import RequestProject.Deligne.Noether.GenericSections

/-! Axiom audit for N13GI: `H⁰(X_K, 𝒪) = K` from geometric irreducibility of the generic fibre;
connected closed fibres of a projective flat integral model (no `Γ(X, 𝒪_X) ↪ K` premise). -/

open ArithCoh.Deligne.Noether

#print axioms finrank_eq_one_of_isDomain_tensor
#print axioms isDomain_tensor_of_irreducible
#print axioms finrank_eq_one_of_geometricallyIrreducible
#print axioms algebraMap_ΓR_injective_of_generic
#print axioms tensor_frac_injective_isDomain
#print axioms exists_injective_global_toFrac
#print axioms exists_mem_generic_of_geometricallyIrreducible
#print axioms fibre_isConnected_of_geometricallyIrreducible
#print axioms curve_fibre_isConnected
