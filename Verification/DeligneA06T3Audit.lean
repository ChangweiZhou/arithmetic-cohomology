import RequestProject.Deligne.A06T3Rank

/-! Axiom audit for A06 T3: `H⁰(X, 𝒪) = 𝓞_K`, its dual, the exact target-3 (3a) statement
`H1OmegaDualTarget`, the reduction `h1OmegaDual_iff_trace`, `h⁰(X_σ, 𝒪) = h¹(X_σ, ω)` and
`finrank_{𝓞_K} H¹(X, ω) = 1`. Target 3 itself is NOT proved (open input: torsion-free + surjective trace). -/

open ArithCoh.Deligne.A06.T3

#print axioms dual_isTorsionFree
#print axioms isTorsionFree_of_equiv_dual
#print axioms dualEquivOfEquivSelf
#print axioms bijective_of_surjective_of_finrank_eq_one
#print axioms surjective_iff_forall_maximal
#print axioms finrank_tensor_eq
#print axioms global_finite
#print axioms algebraMap_global_bijective
#print axioms unitSectionsEquiv
#print axioms h0UnitEquiv
#print axioms h0UnitDualEquiv
#print axioms H1OmegaDualTarget
#print axioms h1Omega_finite
#print axioms h1Omega_isTorsionFree_of_equiv
#print axioms h1OmegaDual_iff_trace
#print axioms h1OmegaDualTarget_of_trace
#print axioms h1OmegaDualTarget_of_complexRank
#print axioms omega_affine_H1
#print axioms finrank_h0_unit_eq_h1_omega_of_dualChart
#print axioms finrank_h0_unit_eq_h1_omega_proof
#print axioms h1Omega_finrank_eq_one
#print axioms h1OmegaDualTarget_of_surjectiveTrace
