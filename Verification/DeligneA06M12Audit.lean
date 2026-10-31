import RequestProject.Deligne.ChartFiniteTorsionFree

/-! Axiom audit for A06 M12: chart rings of any `SchemeP1Chart` are finite (valuative criterion)
and torsion-free (smoothness), and FRR's statement from `e`, `hSmooth` and a bare chart. -/

open ArithCoh.Deligne.A06

#print axioms TF.tors
#print axioms TF.mem_smul_tors
#print axioms TF.eq_zero_of_mul_eq_zero
#print axioms TF.exists_der_unit
#print axioms TF.exists_eq_algebraMap
#print axioms TF.res_const
#print axioms TF.isTorsionFree_of_locally
#print axioms CF.ev
#print axioms CF.ev_res
#print axioms CF.ev_comp
#print axioms CF.ev_SpecMap
#print axioms CF.cancel_SpecMap
#print axioms CF.fromSpec_comp
#print axioms CF.preimage_eq_top
#print axioms CF.existence
#print axioms CF.finite_of_cover
#print axioms SchemeP1Chart.finite0
#print axioms SchemeP1Chart.finite1
#print axioms SchemeP1Chart.torsionFree0
#print axioms SchemeP1Chart.torsionFree1
#print axioms arakelovAlgebraicSerreDualityRank_of_schemeChart
