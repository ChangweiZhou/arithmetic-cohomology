import RequestProject.Deligne.FRR.E09NodeTate

/-! Axiom audit for E09 (b'), node thickness (worker wF1): over a Henselian (e.g. complete) DVR the
Jacobian quotient of the specialised Tate equation `y² + xy = x³ + a₄x + a₆` localises at its node
to `R/(Δ)`, of length `v(Δ_min) = v(q₀)`. -/

open ArithCoh.Deligne.FRR

#print axioms frrNode_isUnit_add
#print axioms frrNode_hensel_root
#print axioms frrNode_sub_eval_mem
#print axioms frrNode_pderiv_x
#print axioms frrNode_pderiv_y
#print axioms frrNode_mul_mem
#print axioms frrNode_eval_F
#print axioms frrNode_eval_Fx
#print axioms frrNode_eval_Fy
#print axioms frrNode_eval_unit
#print axioms frrNode_map_jac
#print axioms frrNode_jacobian_thickness
#print axioms frrNode_ord_eq_addVal
#print axioms frrNode_tate_factor
#print axioms frrNode_tate_jacobian
#print axioms frrNode_tate_thickness
