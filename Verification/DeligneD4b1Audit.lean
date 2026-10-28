import RequestProject.Deligne.CurveBridge

/-! Axiom audit for Deligne D4b-1: two-chart Čech complexes, their base change, the divisor
sequence `M(−D) → M → M|_D` with compatible fibre-product models, `(7.2.1)` for `𝒪(D)` on the
actual Čech models, and the identification with `main`'s actual Čech complex. -/

open ArithCoh.Deligne

#print axioms cech2_baseChange
#print axioms fp_isQIso
#print axioms fp_flat
#print axioms fp_finite
#print axioms fp_projective
#print axioms exists_fp_gen
#print axioms resD_surjective
#print axioms cechSES0_exact
#print axioms fp_ses
#print axioms ses1
#print axioms twoChart_detDivisor
#print axioms c0Equiv_apply
#print axioms cech_eq_cech2
