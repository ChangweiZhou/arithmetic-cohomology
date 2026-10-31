import RequestProject.Deligne.FRR.ZClosedPointProduct

/-! Axiom audit for Z15F: (a) the DVR at a closed point of the generic fibre, (b) `K(X) ⊗_K K'` a domain, and
the product inequality over `K` from a closed point of `X_K` (row Z15 `hmul`, worker wF1). -/

open ArithCoh.Deligne.FRR

#print axioms frrZ_residueFieldMap_bijective
#print axioms frrZ_stalkMap_bijective
#print axioms frrZ_stalkMap_isIso
#print axioms frrZ_residueFieldMap_isIso
#print axioms frrZGenBase_isPreimmersion
#print axioms frrZGenBase_flat
#print axioms frrZGenBase_apply
#print axioms frrZ_genericFibre_over
#print axioms frrZ_genericFibre_range
#print axioms frrZ_fiber_two_points
#print axioms frrZ_genericFibre_closed_ne_generic
#print axioms frrZ_stalk_dim_add_one_le
#print axioms frrZ_exists_specialization
#print axioms frrZ_isDVR_of_regular_dim_one
#print axioms frrZ_stalk_isDVR
#print axioms frrZBaseGerm
#print axioms frrZBaseGerm_isUnit_iff
#print axioms frrZ_fromSpecStalk_comp
#print axioms frrZStalkK
#print axioms frrZStalkK_algebraMap
#print axioms frrZStalkK_isScalarTower
#print axioms frrZ_residue_compat
#print axioms frrZ_genericFibre_over_bot
#print axioms frrZ_residueFieldMap_stalkK
#print axioms frrZResidueEquiv
#print axioms frrZResidueAlgEquiv
#print axioms frrZ_residue_finite
#print axioms frrZ_isDomain_of_unique_prime
#print axioms frrZ_genericResidue_unique_prime
#print axioms frrZ_genericFibre_generic
#print axioms frrZ_stalk_generic_bijective
#print axioms frrZ_residue_bijective_of_isField
#print axioms frrZGenResK
#print axioms frrZFunctionFieldResidue
#print axioms frrZ_functionField_tensor_isDomain
#print axioms frrZ_genericFibre_closedPoint_isDVR
#print axioms frrZ_finrank_add_le_mul_of_closedPoint
