import RequestProject.Deligne.FRR.ZKChartCover
import RequestProject.Deligne.FRR.ZKChartDedekind
import RequestProject.Deligne.FRR.ZKPlaceDVR
import RequestProject.Deligne.FRR.ZKChartOrders
import RequestProject.Deligne.FRR.ZKChartNormal

/-! Axiom audit for Z15U: the charts `Wᵢ` of `X_σ` and `H¹(X_σ, L_σ) ≃ coker` ((R3) step 2), horizontal primes on
`V₀ ∪ V₁` ((G4)), chart algebra structures / Dedekind charts / duals by orders ((G0)), orders of a Dedekind domain vs.
the local DVR ((G2) algebra), chart sections of `O(D)` by orders and normality of the chart rings ((G1)), chart lattices
as fractional ideals ((G3)) (row Z15 `hdual`, worker wF1). -/

open ArithCoh.Deligne.FRR

#print axioms frrZKW0_affine
#print axioms frrZKW1_affine
#print axioms frrZ_complexFibreToGeneric_isAffineHom
#print axioms frrZ_complexFibre_compactSpace
#print axioms frrZ_complexLine_isQuasicoherent
#print axioms frrZK_complexH1Equiv
#print axioms frrZK_complexH1_finrank
#print axioms frrZK_horizontal_mem_chart
#print axioms zd_chart_towerE
#print axioms zd_chart_towerA
#print axioms zd_chart_gen
#print axioms zd_chart_isFractionRing
#print axioms zd_chart_isIntegralClosure
#print axioms zd_chart_isDedekindDomain
#print axioms zd_chart0_inj
#print axioms zd_chart0_gen
#print axioms zd_chart1_inj
#print axioms zd_chart1_coe
#print axioms zd_chart1_gen
#print axioms zd_chart0_isDedekindDomain
#print axioms zd_chart1_isDedekindDomain
#print axioms zd_chart0_places
#print axioms zd_chart1_places
#print axioms zdOrd_mul
#print axioms zdOrd_zpow
#print axioms zdOrd_algebraMap_nonneg
#print axioms zd_mem_of_ord_nonneg
#print axioms zdOrd_algebraMap_eq_zero
#print axioms zd_exists_ord_one
#print axioms zd_ord_nonneg_iff
#print axioms zd_ord_eq_of_dvr
#print axioms frrZ_mem_ratOn_iff_ord
#print axioms frrZConstUnitR
#print axioms frrZConstMonoidR
#print axioms frrZRatOnR
#print axioms frrZ_mem_span_ratOn_iff_ord
#print axioms frrZ_stalk_range_integral
#print axioms frrZ_mem_span_germ_iff
#print axioms frrZ_chart_isIntegrallyClosed
#print axioms zd_subalgebra_isFractionRing
#print axioms zdFracOf
#print axioms zdFracOf_coe
#print axioms zdFracOf_ne_zero
