import RequestProject.Deligne.ChartKaehlerTrace

/-! Axiom audit for A06 M11: `KaehlerTraceChart` constructed for every `SchemeP1Chart` of `X_σ` with
finite torsion-free chart rings (handoff item 4), and FRR's statement from `e`, `hSmooth` and a chart. -/

open ArithCoh.Deligne.A06 ArithCoh.Deligne.A06.LC ArithCoh.Deligne.A06.KTC

#print axioms jinv_injective
#print axioms iotaK
#print axioms lmap_injective
#print axioms lmap_invert_toLaurent
#print axioms lmap_twist
#print axioms nu_unique
#print axioms tauL
#print axioms nu01
#print axioms nu01_map
#print axioms nu01_smul
#print axioms cross_poly
#print axioms crossHom
#print axioms crossHom_K
#print axioms crossHom_comp_tauL
#print axioms betaL
#print axioms trace_betaL
#print axioms nu01_map1
#print axioms trD_poly
#print axioms dualTrD
#print axioms kdualX
#print axioms kdualX_apply
#print axioms ev01_symm_apply
#print axioms hom01_pow
#print axioms res0_rho0
#print axioms b0
#print axioms G0
#print axioms Psi01
#print axioms b01
#print axioms b01_map
#print axioms b01_h0
#print axioms b01_smul
#print axioms lmap_b01
#print axioms b1
#print axioms b01_h1
#print axioms ArithCoh.Deligne.A06.kaehlerTraceChart
#print axioms ArithCoh.Deligne.A06.arakelovAlgebraicSerreDualityRank_of_chart
