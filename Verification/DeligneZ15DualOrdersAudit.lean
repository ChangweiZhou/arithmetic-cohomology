import RequestProject.Deligne.FRR.ZKCountMem
import RequestProject.Deligne.FRR.ZKDualCount
import RequestProject.Deligne.FRR.ZKDualOrders

/-! Axiom audit for Z15S: membership by orders in fractional ideals of a Dedekind domain, the chart rings are
Dedekind (integral closure of `K[x]`), `Iᵛ = Bᵛ·I⁻¹` by orders on both charts, the divisor `κ` and
`I₀ᵛ ∩ x⁻²I₁ᵛ = {z : (κ − d) + ord z ≥ 0 at the horizontal places}` (row Z15 `hdual`, (R4)(a)–(d) algebra, worker wF1). -/

open ArithCoh.Deligne.FRR

#print axioms zd_le_one_of_count_nonneg
#print axioms zd_mem_iff_count
#print axioms zdDivIdeal
#print axioms count_zdDivIdeal
#print axioms zd_mem_zdDivIdeal_iff
#print axioms zd_eq_zdDivIdeal
#print axioms zd_count_of_mem_iff
#print axioms zd_isIntegrallyClosed_of_iInf
#print axioms zd_isIntegralClosure
#print axioms zd_isDedekindDomain
#print axioms zd_trDual0_coe
#print axioms zd_trDual1_mem
#print axioms zd_traceDual_coe_eq
#print axioms zd_traceDual_mem_iff
#print axioms zd_trDual0_mem_iff
#print axioms zd_trDual1_mem_iff
#print axioms zd_count_of_places
#print axioms zd_mem_dual_places
#print axioms zd_support_count_finite
#print axioms zd_trDual0_places
#print axioms zd_trDual1_places
#print axioms zdKappaFun
#print axioms zdKappaFun_support_finite
#print axioms zdKappa
#print axioms zd_dual_places_iff
