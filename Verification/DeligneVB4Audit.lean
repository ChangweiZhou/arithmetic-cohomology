import RequestProject.Deligne.VecBundleP1Mat
import RequestProject.Deligne.VecBundleP1
import RequestProject.Deligne.VecBundleRR
import RequestProject.Deligne.VecBundleAddBC

/-! Axiom audit for §9 inputs VB4: rank-`n` bundles on a `P1Cover` (`π_*` is a vector bundle on
`ℙ¹_R`), their determinant `L_{det G}`, Theorem 9.9(iii) for actual vector bundles (hypothesis-free
on `ℙ¹_R`), and base change of the additivity isomorphism. -/

open ArithCoh.Deligne ArithCoh.Deligne.RR ArithCoh.Deligne.RR.P1C

#print axioms P1Cover.mulMat_add
#print axioms P1Cover.e01_mul_ρ1
#print axioms P1Cover.vbm
#print axioms P1Cover.vbm_mul
#print axioms P1Cover.vbm'_mul
#print axioms P1Cover.blockEquiv
#print axioms P1Cover.vco_r0
#print axioms P1Cover.vco_r1
#print axioms P1Cover.topWedge_transition
#print axioms P1Cover.vbun
#print axioms P1Cover.vbun_rk
#print axioms P1Cover.detUnit
#print axioms P1Cover.detBun
#print axioms rr12Vec
#print axioms rr12VecP1
#print axioms CxSES.baseChange
#print axioms detSESK_baseChange
#print axioms RRBunModel.SES.Model.add_baseChange
