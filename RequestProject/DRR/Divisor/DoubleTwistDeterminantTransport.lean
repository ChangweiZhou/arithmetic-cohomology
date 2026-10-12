module

public import RequestProject.DRR.Divisor.DoubleTwistCommutation
public import RequestProject.SerreLambda.ArithmeticSerreCanonical

/-!
# Actual S6 determinant map induced by interchanging two Cartier kernels

The original geometric kernel sheaf isomorphism
  N(-F)(-E) ≅ N(-E)(-F)
is constructed in DoubleTwistCommutation from the two original ideal
sheaves, their honest tensor isomorphisms, and the frame commutor.

The existing `arithmeticLambdaIsoMap` carries that SAME geometric sheaf
isomorphism to the original, independently chosen integral S6 determinant
lines. This is an actual O_K-linear equivalence with H¹ and torsion retained;
it does not follow from an abstract equality in Pic(O_K).

Missing: prove that the original **two-stage insertion maps** and the two
supported quotient filtrations commute under this determinant interchange,
with the required graded/Koszul symmetry. No Quillen metric or unrestricted
vertical divisor is constructed by this transport.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The ACTUAL original arithmetic S6 integral determinant transport
between opposite orders of two finite-flat Cartier kernel twists. -/
def arithmeticDoubleTwistLambdaEquiv
    (C : LCIProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    arithmeticLambdaLine C (twistDown E.ι (twistDown F.ι N))
      (locallyRankOne_twistDown E.ι (twistDown F.ι N) E.cartier
        (locallyRankOne_twistDown F.ι N F.cartier hN)) ≃ₗ[𝓞 K]
    arithmeticLambdaLine C (twistDown F.ι (twistDown E.ι N))
      (locallyRankOne_twistDown F.ι (twistDown E.ι N) F.cartier
        (locallyRankOne_twistDown E.ι N E.cartier hN)) :=
  arithmeticLambdaIsoMap C
    (locallyRankOne_twistDown E.ι (twistDown F.ι N) E.cartier
      (locallyRankOne_twistDown F.ι N F.cartier hN))
    (locallyRankOne_twistDown F.ι (twistDown E.ι N) F.cartier
      (locallyRankOne_twistDown E.ι N E.cartier hN))
    (doubleTwistDownCommutes C.toProjectiveFlatRelativeCurve E F N hN)

end ArithCoh.DRR.Divisor
