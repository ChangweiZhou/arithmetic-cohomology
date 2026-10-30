import RequestProject.Deligne.DegreeHyp

/-! Axiom audit for Deligne H3a (worker H): the degree `deg L_u = χ(L_u) − χ(𝒪)` on `P1Cover`s,
model independence of `χ`, additivity, and the regressions on `ℙ¹_R` and hyperelliptic curves. -/

open ArithCoh.Deligne ArithCoh.Deligne.P1Cover ArithCoh.Deligne.Mgc

#print axioms model_euler_eq
#print axioms CBun.eulerChar_eq_of_model
#print axioms GDiv.eulerChar_step
#print axioms P1Cover.degL_mul_mov
#print axioms P1Cover.degL_mov
#print axioms P1Cover.degL_mul
#print axioms P1Cover.degL_inv
#print axioms P1Cover.degL_zpow
#print axioms P1Cover.eSec_one_d
#print axioms P1Cover.degL_xU_zpow
#print axioms P1Cover.degL_self
#print axioms MonoData.xPow_eq_zpow
#print axioms hypOmega_w
#print axioms hyp_degL_omega
