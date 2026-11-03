module

public import RequestProject.DRR.Divisor.FrameTensorSwapCoherence
public import RequestProject.DRR.Divisor.DoubleTwistNormalizedSwap

/-!
# The two genuine original double-Cartier kernel interchanges coincide

The older arithmetic DRR path built `doubleTwistDownCommutes` using
the original common-frame tensor commutor. The newer source built
`doubleTwistNormalizedSwapIso` using the sheafified symmetric
braiding, normalized on actual original pure tensors.

`FrameTensorSwapCoherence` now identifies these two central
tensor symmetries as morphisms of the SAME sheafTensor objects,
using the genuine original chart multiplication.

The remaining factors in both double-twist isomorphisms are
identical original `twistDownTensorIso` and the same
`tensorAssocLineIso`; thus this source identifies the two
double-twist isomorphisms themselves, not just their abstract
isomorphism classes. Applying the SAME original
`arithmeticLambdaIsoMap` then also identifies the two
specific integral S6 determinant transports.

This discharges the FRAME-COMMUTOR-CHOICE comparison at the
source level. The distinct three-factor ASSOCIATOR normalization,
equality of the two original kernel-inclusion composites,
supported quotient S6 determinant exchange and Koszul signs
remain genuine obligations.

No Lean compilation or executed kernel-axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.HorizontalIteration ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The ORIGINAL common-frame double-kernel interchange is exactly
the independently constructed intrinsic symmetric interchange.
The equality retains the actual sheaf maps and their multiplication
orientation, not just an equality in the Picard group. -/
theorem doubleTwistDownCommutes_eq_normalized
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    doubleTwistDownCommutes C E F N hN =
      doubleTwistNormalizedSwapIso C E F N hN := by
  let O : C.X.Modules := SheafOfModules.unit C.X.ringCatSheaf
  let IE : C.X.Modules := twistDown E.ι O
  let IF : C.X.Modules := twistDown F.ι O
  have hIE : LocallyRankOne IE := locallyRankOne_twistDownUnit E
  have hIF : LocallyRankOne IF := locallyRankOne_twistDownUnit F
  have hs :
      tensorCommLineIso IE IF hIE hIF =
        canonicalSheafTensorSwap IE IF :=
    Iso.ext (tensorCommLineIso_eq_canonical IE IF hIE hIF)
  dsimp only [doubleTwistDownCommutes, doubleTwistNormalizedSwapIso]
  rw [hs]

/-- Hence the independently constructed original S6 determinant
transport maps coincide: the frame-comparison path does NOT
introduce an additional unit factor at the integral line level. -/
theorem arithmeticDoubleTwistLambdaEquiv_eq_normalized
    (C : LCIProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    arithmeticDoubleTwistLambdaEquiv C E F N hN =
      arithmeticDoubleTwistNormalizedSwapLambdaEquiv C E F N hN := by
  unfold arithmeticDoubleTwistLambdaEquiv
    arithmeticDoubleTwistNormalizedSwapLambdaEquiv
  rw [doubleTwistDownCommutes_eq_normalized
    C.toProjectiveFlatRelativeCurve E F N hN]

end ArithCoh.DRR.Divisor
