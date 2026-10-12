import RequestProject.Faltings.Calculus.ForwardOriginalBaseNormalization

/-!
# Faltings forward §1/§2 local geometry audit — deliberately narrow

The actual local producer has no dependency on any unverified §1
Finsupp chart-refinement draft. It reuses the geometric projective
curve and the already established local Cartier restriction quotients.
This file is NOT a verification receipt until the pinned compiler
actually runs. Do not trigger a full repository build.
-/

#check ArithCoh.Faltings.Calculus.schemeCartierMultiplicity
#check ArithCoh.Faltings.Calculus.schemeCartierMultiplicity_length
#check ArithCoh.Faltings.Calculus.schemeCartierMultiplicity_symm
#check ArithCoh.Faltings.Calculus.schemeCartierMultiplicity_frame_change
#check ArithCoh.Faltings.Calculus.schemeTotalArithmeticKernel_frame_change
#check ArithCoh.Faltings.Calculus.schemeArakelovPairing_frame_change
#check ArithCoh.Faltings.Calculus.projectiveCurveArakelovPairing_symm_of_localCartier
#check ArithCoh.Faltings.Calculus.schemeCartierIntersectionAt_mul_left
#check ArithCoh.Faltings.Calculus.schemeCartierIntersectionAt_toNat_mul_left
#check ArithCoh.Faltings.Calculus.schemeFiniteArithmeticIntersection_mul_left
#check ArithCoh.Faltings.Calculus.originalSurfaceBaseIdeal
#check ArithCoh.Faltings.Calculus.originalSurfaceFiniteIntersection_mul_left
#check ArithCoh.Faltings.Calculus.originalSurfacePrimePairKernel_symm
#check ArithCoh.Faltings.Calculus.originalSurfacePrimePairKernel_frame_change
#check ArithCoh.Faltings.Calculus.originalSurfaceArakelovPairing_frame_change

#print axioms ArithCoh.Faltings.Calculus.schemeCartierMultiplicity_length
#print axioms ArithCoh.Faltings.Calculus.schemeCartierMultiplicity_symm
#print axioms ArithCoh.Faltings.Calculus.schemeCartierMultiplicity_frame_change
#print axioms ArithCoh.Faltings.Calculus.schemeArakelovPairing_frame_change
#print axioms ArithCoh.Faltings.Calculus.schemeFiniteArithmeticIntersection_mul_left
#print axioms ArithCoh.Faltings.Calculus.originalSurfaceFiniteIntersection_mul_left
#print axioms ArithCoh.Faltings.Calculus.originalSurfacePrimePairKernel_symm
#print axioms ArithCoh.Faltings.Calculus.originalSurfaceArakelovPairing_frame_change
