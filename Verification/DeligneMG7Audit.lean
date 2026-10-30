import RequestProject.Deligne.MonogenicCoverIso

/-! Axiom audit for Deligne MG7 (worker D): isomorphisms of `P1Cover`s and transport of `L_u`,
`λ`, `pairDet`; base change of monogenic covers as such an isomorphism. -/

open ArithCoh.Deligne ArithCoh.Deligne.Mgc

#print axioms CoverIso.unit_mul
#print axioms CoverIso.cech_comm
#print axioms CoverIso.lamIso
#print axioms CoverIso.prIso
#print axioms MonoData.bcCoverIso
