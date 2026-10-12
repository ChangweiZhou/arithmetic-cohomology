module

public import RequestProject.Archimedean.WentworthForwardRealGraphCore
public import RequestProject.Archimedean.WentworthReverseFayBanachDivision
public import RequestProject.Archimedean.WentworthForwardReverseJumpBridge

set_option autoImplicit false

/-!
# Source-matched audit for the merged Wentworth two-front sweep

This is a focused consumer only. It should be checked AFTER the
producer modules compile, using the pinned Lean 4.28/Mathlib cache.
Do NOT trigger a whole-repository workflow or GitHub Actions while
the user's Actions budget is exhausted.

Successful compilation and standard-only recursive axiom output
remain outstanding; these commands have not been executed here.
-/

#print axioms ArithCoh.Archimedean.WentworthCircle.realFourierGraphSpan_closure_contains_real_absD
#print axioms ArithCoh.Archimedean.WentworthReverse.fayBanach_factor_of_zero
#print axioms ArithCoh.Archimedean.WentworthReverse.fayCompactFamily_factor_uniform
#print axioms ArithCoh.Archimedean.Wentworth.jumpModelNormalizedDet_eq_half
#print axioms ArithCoh.Archimedean.WentworthReverse.jump_ratio_half_implies_log_limit
#print axioms ArithCoh.Archimedean.WentworthReverse.logQ_prop51_from_forward_jump_ratio
