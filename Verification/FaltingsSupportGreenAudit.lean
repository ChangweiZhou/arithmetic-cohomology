import RequestProject.Faltings.Support.GreenExpansion

open ArithCoh.Faltings.Elliptic in
example {τ : ℂ} (hτ : 0 < τ.im) : FaltingsEllipticPrintedGreenExpansion τ :=
  ArithCoh.Faltings.Support.faltingsEllipticPrintedGreenExpansion_of_im_pos hτ

#print axioms ArithCoh.Faltings.Support.faltingsGreen_sum_Icc_symm
#print axioms ArithCoh.Faltings.Support.faltingsGreenTerm_summable_pos
#print axioms ArithCoh.Faltings.Support.faltingsGreen_tendsto_expansion_strip
#print axioms ArithCoh.Faltings.Support.faltingsGreen_torusGreen_add_int_mul_tau
#print axioms ArithCoh.Faltings.Support.faltingsEllipticPrintedGreenExpansion_of_im_pos
#print axioms ArithCoh.Faltings.Support.faltingsGreen_hasSum_neg_log
#print axioms ArithCoh.Faltings.Support.faltingsGreen_norm_geom_partial_le
#print axioms ArithCoh.Faltings.Support.faltingsGreen_tendsto_log_series
#print axioms ArithCoh.Faltings.Support.faltingsGreen_hasSum_lambert_log
#print axioms ArithCoh.Faltings.Support.faltingsGreenTwoSidedExp
#print axioms ArithCoh.Faltings.Support.faltingsGreenTwoSidedExp_continuous
#print axioms ArithCoh.Faltings.Support.faltingsGreenTwoSidedExp_norm
#print axioms ArithCoh.Faltings.Support.faltingsGreenTwoSidedExp_of_nonneg
#print axioms ArithCoh.Faltings.Support.faltingsGreenTwoSidedExp_of_nonpos
#print axioms ArithCoh.Faltings.Support.faltingsGreenTwoSidedExp_fourier
#print axioms ArithCoh.Faltings.Support.faltingsGreen_rpow_neg_two
#print axioms ArithCoh.Faltings.Support.faltingsGreenTwoSidedExp_isBigO
#print axioms ArithCoh.Faltings.Support.faltingsGreenTwoSidedExp_fourier_isBigO
#print axioms ArithCoh.Faltings.Support.faltingsGreenTwoSidedExp_hasSum_periodize
#print axioms ArithCoh.Faltings.Support.faltingsGreen_hasSum_poisson_row
#print axioms ArithCoh.Faltings.Support.faltingsGreen_jq_sq
#print axioms ArithCoh.Faltings.Support.faltingsGreen_torusGreen_eq_log_series
#print axioms ArithCoh.Faltings.Support.faltingsGreenTerm
#print axioms ArithCoh.Faltings.Support.faltingsGreen_norm_sq_sub
#print axioms ArithCoh.Faltings.Support.faltingsGreenTerm_hasSum_row_zero
#print axioms ArithCoh.Faltings.Support.faltingsGreenTerm_hasSum_row_neg
#print axioms ArithCoh.Faltings.Support.faltingsGreenTerm_conj_neg
#print axioms ArithCoh.Faltings.Support.faltingsGreenTerm_row_pair
