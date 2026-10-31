import RequestProject.Deligne.FRR.E09Cusp

/-! Axiom audit for E09 step (1) (worker wF1): `g₂³ − 27g₃²` on `⟨1, τ⟩` is a level-one weight-12
cusp form with `q`-coefficient `(2π)¹²`, hence `(2π)¹²·Δ` for any normalized generator `Δ`. -/

open ArithCoh.Deligne.FRR

#print axioms frrTau_indep
#print axioms frrTau_G_eq_tsum_eisSummand
#print axioms frr_bernoulli_six
#print axioms frr_riemannZeta_six
#print axioms frr_E_apply
#print axioms frrTau_G_eq_E
#print axioms frrTau_g₂_eq
#print axioms frrTau_g₃_eq
#print axioms frrTau_disc_eq_E
#print axioms frr_sigma_le_pow
#print axioms frr_norm_q_le
#print axioms frr_sigmaSeries_div_q_tendsto
#print axioms frr_E4_eq
#print axioms frr_E6_eq
#print axioms frr_E4cube_sub_E6sq_div_q_tendsto
#print axioms frrTauDisc_div_q_tendsto
#print axioms frrTauDisc_isZeroAtImInfty
#print axioms frrDiscModularForm_coe
#print axioms frrDiscCusp
#print axioms frrDiscCusp_apply
#print axioms frrTauDisc_eq_of_unique
