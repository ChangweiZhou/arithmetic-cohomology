import RequestProject.Deligne.QIsoCohomology
import RequestProject.Deligne.SerreRank
import RequestProject.Deligne.P1CoverSerreRank
import RequestProject.Deligne.ArakelovSerreRankBridge

/-! Axiom audit for A06 M1: rank Serre duality on a `P1Cover` over a field, and the conditional
bridge to FRR's `ArakelovAlgebraicSerreDualityRank`. -/

open ArithCoh.Deligne ArithCoh.Deligne.RR.P1C ArithCoh.Deligne.A06

#print axioms IsQIso.cohH0Equiv
#print axioms IsQIso.cohH1Equiv
#print axioms finrank_ker_dualD
#print axioms finrank_coker_dualD
#print axioms SerreData.finrank_h0_dual_eq_h1
#print axioms SerreData.finrank_h1_dual_eq_h0
#print axioms sD_cech_iso
#print axioms p1Cover_finrank_h1_eq_h0_omega
#print axioms p1Cover_finrank_h0_eq_h1_omega
#print axioms p1Cover_finrank_h1_unit_eq_h0_omega
#print axioms p1Cover_finrank_h0_unit_eq_h1_omega
#print axioms arakelovAlgebraicSerreDualityRank_of_serreModel
#print axioms arakelovAlgebraicSerreDualityRank_of_p1CoverModel
