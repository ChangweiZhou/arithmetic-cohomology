import RequestProject.Deligne.FRR.ZKLatticeH1
import RequestProject.Deligne.FRR.ZKLatticeH0

/-! Axiom audit for Z15R: the lattice `H¹` is `K·Γ(V₀⊓V₁, O(D)) / (I₀ + I₁)` and the dual lattice `H⁰` is
`I₀ᵛ ∩ x⁻² I₁ᵛ` (trace duals), i.e. basis-free forms of `hD1`, `hD0` (row Z15 `hdual`, (R3)(a), (R4)(a), worker wF1). -/

open ArithCoh.Deligne.FRR

#print axioms zd_range_cech_map
#print axioms zd_cech_quot_equiv
#print axioms frrZK_lat01_eq
#print axioms frrZK_h1_finrank_eq
#print axioms zd_ker_cech_equiv
#print axioms zdTrDual0
#print axioms zdTrDual1
#print axioms zd_h0_dual_finrank
