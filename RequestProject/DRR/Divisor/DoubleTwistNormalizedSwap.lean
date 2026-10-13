module

public import RequestProject.DRR.Divisor.CanonicalTensorSymmetry
public import RequestProject.DRR.Divisor.DoubleTwistDeterminantTransport
public import RequestProject.DRR.Divisor.OriginalIdealMultiplicationSymmetry

/-!
# Two original Cartier kernel twists with a normalized tensor interchange

The old `doubleTwistDownCommutes` uses the frame-constructed
`tensorCommLineIso`. This file constructs a second, more suitable
comparison on the SAME original two kernel sheaves, using the
sheafification-braiding symmetry whose action on all original
pure section tensors is proved as `canonicalSheafTensorSwap_tmul`.

That is precisely the interchange appearing in the locally proved
coefficient multiplication law
`orderedIdealCoefficientAction_commutes`:

   a • (b • n) = b • (a • n).

Thus the new sheaf-map source has a SPECIFIED intrinsic swap
normalization. Its other factors are still the repo's existing
tensor associator and the genuinely constructed
`twistDownTensorIso` multiplication equivalences. Full
coherence of those factors with the ORIGINAL kernel embeddings
has NOT been proved. Nor has the old frame-derived comparison
been shown equal to this map.

We also lift this actual source isomorphism to the independently
defined ORIGINAL integral S6 determinant lines by the existing
`arithmeticLambdaIsoMap`, retaining H0/H1/torsion. This does
NOT imply equality of the E/F insertion maps, the supported
quotient exchange, or the Koszul sign.

These are uncompiled source candidates, not certified endpoints.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.HorizontalIteration ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Actual sheaf-level interchange of two ORIGINAL Cartier kernel
twists, replacing only the central frame-derived commutor with the
literal pure-tensor-normalized symmetric sheafification braiding.
The original tensor-kernel isomorphisms and their source are retained. -/
def doubleTwistNormalizedSwapIso (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    twistDown E.ι (twistDown F.ι N) ≅
      twistDown F.ι (twistDown E.ι N) := by
  let O : C.X.Modules := SheafOfModules.unit C.X.ringCatSheaf
  let IE : C.X.Modules := twistDown E.ι O
  let IF : C.X.Modules := twistDown F.ι O
  have hIE : LocallyRankOne IE := locallyRankOne_twistDownUnit E
  have hIF : LocallyRankOne IF := locallyRankOne_twistDownUnit F
  have hNF : LocallyRankOne (twistDown F.ι N) :=
    locallyRankOne_twistDown F.ι N F.cartier hN
  have hNE : LocallyRankOne (twistDown E.ι N) :=
    locallyRankOne_twistDown E.ι N E.cartier hN
  exact
    (twistDownTensorIso E.ι (twistDown F.ι N) hNF).symm ≪≫
    sheafTensorIso (Iso.refl IE) (twistDownTensorIso F.ι N hN).symm ≪≫
    (tensorAssocLineIso IE IF N hIE hIF hN).symm ≪≫
    sheafTensorIso (canonicalSheafTensorSwap IE IF) (Iso.refl N) ≪≫
    tensorAssocLineIso IF IE N hIF hIE hN ≪≫
    sheafTensorIso (Iso.refl IF) (twistDownTensorIso E.ι N hN) ≪≫
    twistDownTensorIso F.ι (twistDown E.ι N) hNE

/-- The actual new normalized source comparison, lifted by the
pre-existing original S6 determinant transport for true geometric
sheaf isomorphisms. Not an abstract Picard equality or free scalar. -/
def arithmeticDoubleTwistNormalizedSwapLambdaEquiv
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
    (doubleTwistNormalizedSwapIso C.toProjectiveFlatRelativeCurve E F N hN)

end ArithCoh.DRR.Divisor
