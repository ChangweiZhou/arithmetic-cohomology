import FaltingsArakelovAdmissibleOmegaGaga

/-! Axiom audit for GAGA in degree one: reductions and `h⁰_∂̄(ω) = g_an`. -/

open ArithCoh.Archimedean ArithCoh.Faltings.RiemannRochConstruction

-- GAGA in degree one: reductions
#print axioms arakelovBaseAct_eq_scalar
#print axioms arakelovHR_finrank_eq
#print axioms arakelovGagaH1UnitFinrank_of_bijective
#print axioms arakelovOmegaH0_finrank_le
#print axioms arakelovGagaH1UnitFinrank_of_serre
-- GAGA in degree one: the analytic line of ω is Ω¹ (formerly ArakelovOmegaDolbeaultH0Forms)
#print axioms arakelovKaehlerTransition_eq_frameCoord
#print axioms arakelovFrameCoordAt_eq_chartDeriv
#print axioms arakelovOmegaCotangentTransition_eq_deriv
#print axioms arakelovChart_deriv_chain
#print axioms arakelovFrameChart_mixed_analyticOnNhd
#print axioms arakelovOmegaCotangentCoefficient_eq_deriv
#print axioms arakelovOmegaToFormVal_indep
#print axioms arakelovOmegaToForm_injective
#print axioms arakelovFormToOmegaVal_indep
#print axioms arakelovFormToOmega_injective
#print axioms arakelovOmegaHolomorphic_finrank_eq_genus
#print axioms arakelovOmegaDolbeaultH0Forms_holds
#print axioms arakelovGagaH1UnitFinrank_of_serre_algebraic
#print axioms arakelovHR1Unit_finite
#print axioms arakelovGagaH1UnitFinrank_of_serre_surjective
#print axioms arakelovOmegaH0AlgebraicRank_of_serre_surjective
