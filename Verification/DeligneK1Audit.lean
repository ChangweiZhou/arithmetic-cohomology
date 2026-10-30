import RequestProject.Deligne.SymmCanonGDiv
import RequestProject.Deligne.SymmCanonP1

/-! Axiom audit for Deligne K1 (worker K): the "canonical up to sign" rows restated with
Deligne's graded symmetry (`pairDetCommDeg`, = `prSymmDeg` on `P1Cover`s), each equal to the old
isomorphism followed by its explicit `(−1)^{deg}` sign. -/

open ArithCoh.Deligne ArithCoh.Deligne.P1Cover ArithCoh.Deligne.RR.P1C

#print axioms smulOfUnit_trans_swap
#print axioms congr_trans_smul_right
#print axioms congr_trans_smul_left
#print axioms arrowCongr_trans_smul
#print axioms trans_arrowCongr_smul
#print axioms negOne_zpow_mul_neg_self
#print axioms ArithCoh.Deligne.pairDetCommDeg
#print axioms mDetMulDeg_eq
#print axioms pairDetDiffDeg_eq
#print axioms degRel_step
#print axioms pairDetDiffGenDeg_eq
#print axioms pairDetDiffGenDeg_eq'
#print axioms ArithCoh.Deligne.RR.thetaVar2_trans_smul
#print axioms pairDetCommDeg_P1
#print axioms mDetMulDeg_P1
#print axioms thetaBetaDeg_eq
#print axioms thetaVar2P1Deg_eq
#print axioms mPrDualDeg_eq
#print axioms sign_dual
#print axioms mPrDualDeg_eq'
