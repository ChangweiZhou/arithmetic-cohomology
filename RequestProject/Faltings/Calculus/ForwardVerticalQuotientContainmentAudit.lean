import RequestProject.Faltings.Calculus.ForwardVerticalQuotientContainment

/-!
Narrow Faltings §2 quotient-containment and actual Cartier-ideal audit.

Run ONLY with the repo-pinned Lean 4.28 toolchain, with a 280s cap:

timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalQuotientContainment.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalQuotientContainmentAudit.lean

No CI executed at source creation. `#print axioms` lines are
pending audit requests, NOT a successful kernel verification.
-/

#check ArithCoh.Faltings.Calculus.numberFieldVertical_quotient_finite_of_containsBasePrime
#check ArithCoh.Faltings.Calculus.numberFieldVertical_quotient_length_ne_top_of_containsBasePrime
#check ArithCoh.Faltings.Calculus.originalHorizontal_globalQuotient_length_ne_top_of_containsVerticalIdeal

#print axioms ArithCoh.Faltings.Calculus.numberFieldVertical_quotient_finite_of_containsBasePrime
#print axioms ArithCoh.Faltings.Calculus.numberFieldVertical_quotient_length_ne_top_of_containsBasePrime
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_globalQuotient_length_ne_top_of_containsVerticalIdeal
