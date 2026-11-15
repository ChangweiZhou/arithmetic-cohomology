import RequestProject.FaltingsTalk.FreyConjecture

/-! Axiom audit for Faltings talk §5, M6: Frey's modular degree conjecture as a Prop on an
abstract assignment of conductor and degree (NOT proved), with the two anti-vacuity checks. -/

open ArithCoh.FaltingsTalk

#check @ModularParametrization
#check @FreyModularDegreeConjecture

#print axioms mordellCurve_Δ
#print axioms frey_of_deg_one
#print axioms not_frey_example
