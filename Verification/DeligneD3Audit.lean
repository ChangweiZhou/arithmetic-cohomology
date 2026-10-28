import RequestProject.Deligne.ProjectiveLine

/-! Axiom audit for Deligne D3 (§6): the norm `N_{A/R}` of a finite locally free algebra,
relative effective divisors finite over the base and `⟨𝒪(D), M⟩ = N_{D/S}(M)`, and the norm,
Weil reciprocity, the symbol relation (6.1.2) and the symmetry sign on `ℙ¹` over any base. -/

open ArithCoh.Deligne

#print axioms detEnd_comp
#print axioms detEnd_eq_det
#print axioms detMulEquiv_natural_end
#print axioms detEnd_shortExact
#print axioms Nm_mul
#print axioms Nm_algebraMap
#print axioms Nm_eq_algebraNorm
#print axioms normOf_smul
#print axioms normMap_normOf
#print axioms normFrameEquiv_apply
#print axioms normOf_frame_change
#print axioms normLine_invertible
#print axioms normTensor_normOf
#print axioms normTensor_indep
#print axioms bcDet_normOf
#print axioms Nm_baseChange
#print axioms EffDiv.addSES
#print axioms EffDiv.nm_add
#print axioms EffDiv.pairingOf_smul
#print axioms EffDiv.pairingAdd_pairingOf
#print axioms EffDiv.pairingAdd_indep
#print axioms nm_ofMonic_eq_det
#print axioms nm_prod_X_sub_C
#print axioms nm_ofMonic_eq_resultant
#print axioms weil_reciprocity
#print axioms nm_baseChange
#print axioms effTrans_symbol
#print axioms symmetry_sign
