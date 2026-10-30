import RequestProject.Deligne.Sec8Curve

/-! Axiom audit for Deligne S8a (worker G): §8 for curves on `P1Cover`s — the symmetry on the
diagonal (8.4 / 6.2 for `N = 1`) and (8.1.1) in `C.pr` form. -/

open ArithCoh.Deligne ArithCoh.Deligne.P1Cover

#print axioms pairDetComm_self_refl
#print axioms P1Cover.prComm_self
#print axioms P1Cover.prComm_trans_prComm
#print axioms P1Cover.prSymm_self
#print axioms P1Cover.prDiv
#print axioms P1Cover.prSymb_mul
#print axioms P1Cover.prSymb_one
