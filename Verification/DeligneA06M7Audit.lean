import RequestProject.Deligne.LocKaehlerDual

/-! Axiom audit for A06 M7: the Jacobian condition from `Ω ⊗ κ(P)` cyclic, and the fundamental
local isomorphism `Ω_{B/k} ≅ Hom_T(B, T)` over a localization `T` of `k[X]`. -/

open ArithCoh.Deligne.A06.MK

#print axioms descendDer
#print axioms descendDer_mk
#print axioms not_cyclic_of_mem
#print axioms jacobian_of_cyclic
#print axioms D_eq_of_equiv
#print axioms locKaehlerEquiv
#print axioms locKaehlerEquiv_D_X
#print axioms locD_eq
#print axioms kaehlerDualLoc
#print axioms trace_eq_kaehlerDualLoc
