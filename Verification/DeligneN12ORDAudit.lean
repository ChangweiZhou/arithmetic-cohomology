import RequestProject.Deligne.Noether.OrdDet
import RequestProject.Deligne.Noether.OrdLine
import RequestProject.Deligne.Noether.OrdPairing

/-! Axiom audit for N12ORD: N12 framework item 1 (orders of sections, morphisms and generic
isomorphisms of lines over a DVR) and the algebraic core of item 3 (order of a norm = colength;
order of a section of the Deligne pairing `⟨𝒪(D), M⟩` via `pairDetGDiv`). -/

open ArithCoh.Deligne.Noether

#print axioms ord_isUnit_noether
#print axioms ord_prod_noether
#print axioms length_quotient_range_eq_ord_det
#print axioms range_lmul_eq
#print axioms ord_norm_eq_length
#print axioms length_coker_comp
#print axioms lineOrd
#print axioms homOrd
#print axioms lineOrd_equiv
#print axioms lineOrd_frame
#print axioms homOrd_eq_lineOrd
#print axioms homOrd_frame
#print axioms homOrd_comp
#print axioms homOrd_equiv
#print axioms ord_mul_of_ne_zero
#print axioms ord_uniformizer
#print axioms ord_pow_uniformizer
#print axioms ord_eq_addVal
#print axioms ord_ne_top_of_ne_zero
#print axioms genOrd
#print axioms genOrd_frame
#print axioms genOrd_smul_pow
#print axioms genOrd_comp
#print axioms genOrd_equiv
#print axioms tensorFrame
#print axioms tensorFrame_apply
#print axioms genOrd_tensor
#print axioms lineOrd_normOf_smul
#print axioms lineOrd_pairDetGDiv
