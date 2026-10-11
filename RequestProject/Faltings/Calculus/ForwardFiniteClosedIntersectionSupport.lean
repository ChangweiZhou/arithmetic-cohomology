import RequestProject.Faltings.Calculus.ForwardProjectiveNoetherianStalk
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Faltings 1984 §2: finite closed-point intersection support FROM geometry

Earlier forward/reverse arithmetic pairing modules supply a finite
index Z of geometric intersection points. In the original arithmetic
surface this must arise from an ACTUAL closed intersection subscheme,
not from an arbitrary finite type.

This module derives it using the original projective-flat curve C:

1. C.f : X -> Spec(O_K) is ACTUALLY proper by its projective embedding.
2. Since Spec(O_K) is affine and compact, X is quasi-compact.
3. Since O_K is Noetherian and C.f is locally of finite type, X is
   locally Noetherian. These are existing Mathlib + repo producers.
4. An ACTUAL closed subscheme i : W -> X is both compact and locally
   Noetherian.
5. If the original scheme-theoretic intersection W has Krull
   dimension zero, W is locally Artinian. A compact locally Artinian
   scheme has FINITELY MANY SCHEME POINTS.

The finite point type and finite image support are CONCLUSIONS,
not fields of a bespoke arithmetic-intersection structure.
The initial zero-dimensionality of the actual intersection W and its
construction as the scheme-theoretic intersection of two Cartier
divisors remain genuine geometric predecessor obligations. No
finite-point set or arithmetic pairing equality is assumed.

Do not conflate this global FINITENESS of points with actual
Cartier length finiteness in the original local stalks, proved
separately by the Artinian quotient producer. The source's finite
residue fields and diagonal Green norm remain independent gates.

Narrow source draft: typecheck and inspect kernel axioms before merging.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The original projective-flat arithmetic curve is quasi-compact.
No independent compactness hypothesis is introduced. -/
theorem projectiveCurve_compactSpace
    (C : ProjectiveFlatRelativeCurve K) :
    CompactSpace C.X := by
  letI : IsProper C.f := C.proper
  exact (quasiCompact_iff_compactSpace C.f).mp inferInstance

/-- The original projective arithmetic surface is locally Noetherian,
from the number-field base and the actual projective morphism. -/
theorem projectiveCurve_locallyNoetherian
    (C : ProjectiveFlatRelativeCurve K) :
    IsLocallyNoetherian C.X := by
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of (𝓞 K))) :=
    inferInstance
  letI : IsProper C.f := C.proper
  haveI : LocallyOfFiniteType C.f := inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian C.f

/-- Compactness and local Noetherianity together yield the original
surface's Noetherian scheme property, not merely an abstract
Noetherian stalk model. -/
theorem projectiveCurve_noetherianScheme
    (C : ProjectiveFlatRelativeCurve K) :
    IsNoetherian C.X := by
  letI : IsLocallyNoetherian C.X :=
    projectiveCurve_locallyNoetherian C
  letI : CompactSpace C.X :=
    projectiveCurve_compactSpace C
  exact {}

/-- The original surface has FINITELY MANY closed intersection points
when the ACTUAL closed intersection subscheme is zero-dimensional.
No finite index, chosen set of points or module-length certificate is
an input. -/
theorem projectiveCurve_closed_zeroDim_finite
    (C : ProjectiveFlatRelativeCurve K)
    {W : Scheme} (i : W ⟶ C.X) [IsClosedImmersion i]
    (hZeroDim : topologicalKrullDim W ≤ 0) :
    Finite W := by
  letI : IsNoetherian C.X := projectiveCurve_noetherianScheme C
  letI : IsLocallyNoetherian W :=
    LocallyOfFiniteType.isLocallyNoetherian i
  letI : IsLocallyArtinian W :=
    IsLocallyArtinian.of_topologicalKrullDim_le_zero hZeroDim
  letI : CompactSpace W :=
    i.isClosedEmbedding.compactSpace
  letI : IsArtinianScheme W := {}
  infer_instance

/-- The ACTUAL set of intersection points in X is finite, as an image
of the genuine finite scheme W rather than an invented finite label. -/
theorem projectiveCurve_closed_zeroDim_image_finite
    (C : ProjectiveFlatRelativeCurve K)
    {W : Scheme} (i : W ⟶ C.X) [IsClosedImmersion i]
    (hZeroDim : topologicalKrullDim W ≤ 0) :
    (Set.range i).Finite := by
  letI : Finite W := projectiveCurve_closed_zeroDim_finite C i hZeroDim
  exact Set.finite_range i

/-- The literal FINSET of intersection support on the original
arithmetic surface, computed from the actual closed immersion. -/
noncomputable def projectiveCurve_closed_zeroDim_support
    (C : ProjectiveFlatRelativeCurve K)
    {W : Scheme} (i : W ⟶ C.X) [IsClosedImmersion i]
    (hZeroDim : topologicalKrullDim W ≤ 0) :
    Finset C.X :=
  (projectiveCurve_closed_zeroDim_image_finite C i hZeroDim).toFinset

/-- This finite support is EXACTLY the image of the original
intersection scheme, including its genuine geometric points. -/
theorem projectiveCurve_closed_zeroDim_support_coe
    (C : ProjectiveFlatRelativeCurve K)
    {W : Scheme} (i : W ⟶ C.X) [IsClosedImmersion i]
    (hZeroDim : topologicalKrullDim W ≤ 0) :
    (projectiveCurve_closed_zeroDim_support C i hZeroDim : Set C.X) =
      Set.range i := by
  exact Set.Finite.coe_toFinset
    (projectiveCurve_closed_zeroDim_image_finite C i hZeroDim)

end ArithCoh.Faltings.Calculus
