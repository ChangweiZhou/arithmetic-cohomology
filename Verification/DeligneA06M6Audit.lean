import RequestProject.Deligne.MonogenicKaehlerDual

/-! Axiom audit for A06 M6: Kähler differentials of a monogenic algebra under the Jacobian
condition, and the fundamental local isomorphism `Ω_{B/k} ≅ Hom_A(B, A)`, `ω ↦ Tr(· ω/dx)`. -/

open ArithCoh.Deligne.A06.MK

#print axioms del_mk
#print axioms D_mk
#print axioms rel
#print axioms psi_iota
#print axioms iota_psi
#print axioms psiE
#print axioms ellE_apply
#print axioms kaehlerDual
#print axioms kaehlerDual_apply
#print axioms kaehlerDual_D
#print axioms trace_eq_kaehlerDual
#print axioms polynomial_D_eq
