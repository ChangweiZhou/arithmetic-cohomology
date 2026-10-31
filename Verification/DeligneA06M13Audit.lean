import RequestProject.Deligne.ChartXSigma

/-! Axiom audit for A06 M13: a `SchemeP1Chart` of `X_σ` is constructed (two integer linear forms with
no common zero), and FRR's `ArakelovAlgebraicSerreDualityRank` follows from `hSmooth` and `e` alone. -/

open ArithCoh.Deligne.A06

#print axioms PC.ratio
#print axioms PC.fromSpec_eq
#print axioms PC.basicOpen_ratio
#print axioms PC.res_ratio
#print axioms PC.awayMap_mul_eq_one
#print axioms PC.val_sum
#print axioms PC.isLocalizationElem_sum
#print axioms PC.isLocalizationElem_self
#print axioms PC.ratio_mul_ratio
#print axioms PC.app_resO
#print axioms PC.chartOfForms
#print axioms D1.exists_gen
#print axioms D1.mem_minimalPrimes
#print axioms D1.height_le_one
#print axioms D1.minimal_of_lt
#print axioms D1.finite_primes
#print axioms AV.form
#print axioms AV.exists_avoid
#print axioms AV.exists_cover
#print axioms XC.finiteType_sec
#print axioms XC.res_surj
#print axioms XC.embσ
#print axioms XC.iSup_W
#print axioms XC.u_self
#print axioms XC.form_eq
#print axioms XC.basicOpen_form
#print axioms XC.exists_forms
#print axioms XC.chart
#print axioms arakelovAlgebraicSerreDualityRank_proof
