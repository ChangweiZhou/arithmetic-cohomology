import RequestProject.Faltings.Elliptic.TorusGreen
import RequestProject.Faltings.Elliptic.TorusDelta
import RequestProject.Faltings.Elliptic.TorusGreenAverage
import RequestProject.Faltings.Elliptic.TorusGreenNormalization
import RequestProject.Faltings.Elliptic.TorusGreenUnique

/-! Axiom audit for milestone M20b (E lane: E07, E03 and E04 in torus form, E05).
Not a `module`: `#print axioms` is not allowed in module files. -/

open ArithCoh.Faltings.Elliptic

-- zeros of θ
#print axioms faltingsElliptic_jacobiTheta₂_eq_zero_iff
-- E03 (torus form)
#print axioms faltingsEllipticTorusGreen_add_one
#print axioms faltingsEllipticTorusGreen_add_tau
#print axioms faltingsEllipticTorusGreen_neg
#print axioms faltingsEllipticTorusGreen₂_symm
#print axioms faltingsEllipticTorusGreen_laplacian
#print axioms faltingsEllipticTorusGreen_sub_log_tendsto
-- E07
#print axioms faltingsEllipticTorusGreen_halfPeriods
#print axioms faltingsElliptic_integral_log_norm_one_sub
#print axioms faltingsElliptic_integral_log_norm_tprod
#print axioms faltingsEllipticTorusGreen_horizontal_average
#print axioms faltingsEllipticTorusGreen_integrable_prod
#print axioms faltingsEllipticTorusGreen_integral_cube
#print axioms faltingsEllipticTorusGreen_integral_eq_zero
-- E04 (torus form)
#print axioms faltingsElliptic_log_sub_green_tendsto
#print axioms faltingsEllipticDzNorm_eq
#print axioms faltingsEllipticDzNorm_div_sqrt
-- E05 (torus form)
#print axioms faltingsEllipticTorusDelta_eq
#print axioms faltingsEllipticThetaNorm_eq_delta
-- E03 uniqueness (TorusGreenUnique)
#print axioms faltingsElliptic_harmonic_periodic_eq_const
#print axioms faltingsEllipticTorusGreen_contDiffAt
#print axioms faltingsEllipticTorusGreen_eq_log_add_reg
#print axioms faltingsEllipticTorusGreenReg_contDiffAt
#print axioms faltingsEllipticTorusGreen_unique
#print axioms faltingsEllipticTorusGreen_eq_of_isGreen
