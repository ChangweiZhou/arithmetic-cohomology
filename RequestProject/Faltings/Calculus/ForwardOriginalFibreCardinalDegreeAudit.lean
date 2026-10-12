import RequestProject.Faltings.Calculus.ForwardOriginalFibreCardinalDegree

/-!
Narrow Faltings §2 finite-fibre arithmetic mass audit.

Source-only driver until a pinned Lean 4.28 local environment runs:
  timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreCardinalDegree.lean
  timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreCardinalDegreeAudit.lean

Do not treat this file as successful elaboration or a kernel certificate.
Do not add to the accepted Faltings umbrella import before these succeed.
-/

#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensor_card_eq_pow_finrank
#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensor_logCard_eq_finrank_logNorm
#check ArithCoh.Faltings.Calculus.originalHorizontal_actualFibre_globalLogCard_eq_finrank_logNorm

#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensor_card_eq_pow_finrank
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensor_logCard_eq_finrank_logNorm
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_actualFibre_globalLogCard_eq_finrank_logNorm
