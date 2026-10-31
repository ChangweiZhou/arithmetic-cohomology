import RequestProject.Deligne.FRR.TorsionBaseChange

/-! Axiom audit for FRR3C: projectivity and the weak Steinitz decomposition over a Dedekind domain;
torsion commutes with base change `O_K → O_{K'}` (FRR row X03, higher rank). -/

open ArithCoh.Deligne.FRR

#print axioms isPrincipalIdealRing_localization
#print axioms projective_of_isTorsionFree
#print axioms equivKerProdOfProjective
#print axioms exists_equiv_pi_ideals
#print axioms mem_torsion_of_finite
#print axioms card_torsion_congr
#print axioms card_torsion_prod
#print axioms card_torsion_tensor_ringOfIntegers
