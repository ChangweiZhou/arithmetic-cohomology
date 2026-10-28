import RequestProject.Deligne.P1Cover

/-! Axiom audit for Deligne D3c-1: curves finite and locally free over `ℙ¹_R`, Serre vanishing,
the moving section with `s|_E = 1` uniformly over `R`, line bundles `L_u` as bundles, and the
divisor of a section as a general divisor step. -/

open ArithCoh.Deligne

#print axioms lamMat_mulVec
#print axioms P1Cover.mulMat_mul
#print axioms P1Cover.bm_spec
#print axioms P1Cover.twist_spec
#print axioms h1_zero
#print axioms P1Cover.h1_vanish
#print axioms P1Cover.h1_twist_vanish
#print axioms P1Cover.exists_section
#print axioms P1Cover.section_restrict_E
#print axioms P1Cover.exists_xpow_mul
#print axioms P1Cover.eq_zero_of_forall_ypow_dvd
#print axioms P1Cover.one_add_y_mul_regular
#print axioms P1Cover.one_add_y_mul_regular01
#print axioms P1Cover.surj_mod
#print axioms P1Cover.bun
#print axioms P1Cover.secDiv
#print axioms P1Cover.eDiv
#print axioms P1Cover.sDiv
#print axioms P1Cover.self
