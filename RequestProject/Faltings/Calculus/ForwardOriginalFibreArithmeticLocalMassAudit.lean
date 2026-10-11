import RequestProject.Faltings.Calculus.ForwardOriginalFibreArithmeticLocalMass

/-!
Focused local arithmetic mass check: run using the repository's Lean
4.28.0 and pinned Mathlib. This source file is NOT a verification
receipt until compilation and #print axioms have been executed.

timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreArithmeticLocalMass.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreArithmeticLocalMassAudit.lean

No CI workflows and no blanket Faltings imports are triggered.
-/

#check ArithCoh.Faltings.Calculus.originalHorizontal_localFibreArithmeticMass
#check ArithCoh.Faltings.Calculus.originalHorizontal_actualFibre_globalLogCard_eq_sum_localMass

#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_localFibreArithmeticMass
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_actualFibre_globalLogCard_eq_sum_localMass
