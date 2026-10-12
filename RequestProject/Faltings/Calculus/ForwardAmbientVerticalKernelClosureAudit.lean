import RequestProject.Faltings.Calculus.ForwardAmbientVerticalKernelClosure

/-!
# Focused original Faltings §2 ambient vertical-stalk proof audit

These #check and #print axioms declarations are a queued kernel audit,
NOT a compiler receipt. Run under the pinned Lean 4.28.0 and
Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365:

  timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardAmbientVerticalPrimeStalk.lean
  timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardAmbientVerticalPrimeHorizontal.lean
  timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardAmbientVerticalKernelClosure.lean
  timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardAmbientVerticalKernelClosureAudit.lean

Each job must finish within five minutes. Do not trigger umbrella
rebuild or GitHub Actions while the budget is exhausted. On errors,
repair a narrow import/declaration instead of introducing replacement
geometry or asserting hKernel as an axiom.
-/

#check ArithCoh.Faltings.Calculus.originalVerticalFibre_basePrime_zero_global
#check ArithCoh.Faltings.Calculus.originalVerticalFibre_basePrime_zero_stalk
#check ArithCoh.Faltings.Calculus.originalVerticalFibre_basePrime_le_stalkKernel
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_basePrime_le_localVerticalIdeal
#check ArithCoh.Faltings.Calculus.originalHorizontal_baseStalkAction_naturality
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_basePrimeGerm_le_verticalImage
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_fibreKernel_localized_withGerm
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_kernelBaseChange_proved
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_localLength_finite_unconditional
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_finiteContribution_unconditional

#print axioms ArithCoh.Faltings.Calculus.originalVerticalFibre_basePrime_zero_global
#print axioms ArithCoh.Faltings.Calculus.originalVerticalFibre_basePrime_zero_stalk
#print axioms ArithCoh.Faltings.Calculus.originalVerticalFibre_basePrime_le_stalkKernel
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_baseStalkAction_naturality
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVertical_basePrimeGerm_le_verticalImage
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVertical_fibreKernel_localized_withGerm
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVertical_kernelBaseChange_proved
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVertical_localLength_finite_unconditional
