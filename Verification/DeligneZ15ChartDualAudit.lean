import RequestProject.Deligne.FRR.ZKChartDedekind
import RequestProject.Deligne.FRR.ZKChartKappa
import RequestProject.Deligne.FRR.ZKAffinePlaces
import RequestProject.Deligne.FRR.ZKAffinePlacesEquiv
import RequestProject.Deligne.FRR.ZKChartPlacesK
import RequestProject.Deligne.FRR.ZKChartLatticeK
import RequestProject.Deligne.FRR.ZKChartKappaK
import RequestProject.Deligne.FRR.ZKChartDualK

/-! Axiom audit for Z15V: the chart rings are Dedekind with explicit exponents `κ₀`, `κ₁` (G0), the places of an affine
chart are `HeightOneSpectrum A` with FRR's order = `zdOrd` (G2, local and global, on `V₀`, `V₁`), chart lattices are
nonzero fractional ideals (G3), `κ = frrZKKappa` and `I₀(d)ᵛ ∩ x⁻²I₁(d)ᵛ = {(κ − d) + div z ≥ 0 at horizontal q}`
(row Z15 `hdual`, (R4) composed in our tree, FRR order facts as named inputs; worker wF1). -/

open ArithCoh.Deligne.FRR

#print axioms zdChartAlgE
#print axioms zdChartAlgF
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
#print axioms zdChart0Kappa
#print axioms zdChart0Kappa_support_finite
#print axioms zd_chart0_places
#print axioms zdChart1Kappa
#print axioms zdChart1Kappa_support_finite
#print axioms zd_chart1_places
#print axioms frrZ_germ_mem_A
#print axioms frrZ_A_le_stalk
#print axioms frrZPsiFun
#print axioms frrZPsiFun_spec
#print axioms frrZPsi
#print axioms frrZPsi_spec
#print axioms frrZPsi_germ
#print axioms frrZPrimeOf
#print axioms frrZPrimeOf_isPrime
#print axioms frrZ_mem_primeIdealOf_iff
#print axioms frrZ_stalk_isLocalization
#print axioms frrZ_mem_stalk_iff
#print axioms frrZPrimeOf_ne_bot
#print axioms frrZChartPts
#print axioms frrZChartPlace
#print axioms frrZChartPlace_injective
#print axioms frrZ_const_isUnit_A
#print axioms frrZChartPlace_surjective
#print axioms frrZChartPlaceEquiv
#print axioms frrZChartPlace_mem_stalk_iff
#print axioms frrZChartPlace_stalk_dvr
#print axioms frrZChartPlace_ord
#print axioms frrZConstSub
#print axioms frrZ_germ_const
#print axioms frrZ_horizontal_iff_const
#print axioms frrZ_germ_constSub
#print axioms frrZ_constSub_ne_zero
#print axioms frrZ_mem_span_germ_iff_const
#print axioms frrZKA0_mem_iff
#print axioms frrZKA1_mem_iff
#print axioms frrZKPlaceEquiv0
#print axioms frrZKPlaceEquiv1
#print axioms frrZKPlace0_ord
#print axioms frrZKPlace1_ord
#print axioms frrZK_lattice_fractionalIdeal
#print axioms frrZKConstUnit
#print axioms frrZPts
#print axioms frrZKA0_isFractionRing
#print axioms frrZKA1_isFractionRing
#print axioms frrZKOrd
#print axioms frrZK_chart_integrallyClosed
#print axioms frrZKA0_isDedekindDomain
#print axioms frrZKA1_isDedekindDomain
#print axioms frrZKKappa0
#print axioms frrZKKappa1
#print axioms frrZK_ord0
#print axioms frrZK_ord1
#print axioms frrZKKappa0_support_finite
#print axioms frrZKKappa1_support_finite
#print axioms frrZKKappa
#print axioms frrZK_chart0_dual
#print axioms frrZK_chart1_dual
#print axioms frrZK_dual_places_iff
