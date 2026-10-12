module

public import RequestProject.Archimedean.WentworthForwardSmallCircleDefect
public import RequestProject.Archimedean.WentworthReverseFayNormalConvergence49

set_option autoImplicit false

/-!
# Unified Wentworth dual-front focused verification

Run ONLY with the pinned Lean 4.28.0 / Mathlib environment,
once available. The source candidates are not yet elaborated
or kernel-certified and these outputs have NOT been executed.

Forward: actual geometric correction tends to zero on small circles.
Reverse: Cauchy coefficient majorant -> HasSum -> analytic Fay division.
-/

#print axioms ArithCoh.Archimedean.geometricFourierDefect_opNorm_le_epsilon_of_width
#print axioms ArithCoh.Archimedean.geometricFourierDefect_eventually_small_atBot
#print axioms ArithCoh.Archimedean.WentworthReverse.fayOppositeSpecialization_zero_of_analytic_germ
#print axioms ArithCoh.Archimedean.WentworthReverse.fayOpposite_hasFPowerSeriesAt_of_local_sum
#print axioms ArithCoh.Archimedean.WentworthReverse.fayOppositeLaurent_summable_of_coeff_bound
#print axioms ArithCoh.Archimedean.WentworthReverse.fay_analytic_quotients_from_bounded_Laurent_germ
