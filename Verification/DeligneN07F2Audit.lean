import RequestProject.Deligne.Noether.ThetaSymplecticF2

/-! Axiom audit for N07 (finite part): theta characteristics over 𝔽₂ — quadratic refinements of
the Weil form ↔ half-integer characteristics, `2^{2g}` of them, `2^{g-1}(2^g ± 1)` even/odd,
Arf invariant = `a·b`, `Sp(2g, 𝔽₂)` acts preserving parity. -/

open ArithCoh.Deligne.Noether

#print axioms charForm_isThetaRefinement
#print axioms charForm_charOfForm
#print axioms thetaRefinementEquiv
#print axioms card_thetaRefinement
#print axioms gaussSum_charForm
#print axioms gaussSum_refinement
#print axioms thetaParity_charForm
#print axioms thetaParity_eq_dot
#print axioms two_mul_card_zeros
#print axioms two_mul_card_even_char
#print axioms two_mul_card_odd_char
#print axioms card_even_thetaRefinement
#print axioms card_odd_thetaRefinement
#print axioms isThetaRefinement_comp
#print axioms thetaParity_comp_equiv
#print axioms f2Symp_eq_J
#print axioms f2Symp_matAct
#print axioms f2SpEquiv
#print axioms thetaRefinement_sp
