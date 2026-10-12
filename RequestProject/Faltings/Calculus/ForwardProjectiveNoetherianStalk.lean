import RequestProject.Faltings.Calculus.FiniteCartierIntersectionArtinian
import RequestProject.Round4E.ProjectiveCurve
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Faltings 1984 §1 -> §2: original arithmetic-surface stalks are Noetherian

This is an actual geometric producer, not a structure field:
  * O_K is Noetherian as the ring of integers of a number field;
  * the projective embedding of ProjectiveFlatRelativeCurve gives an
    actual proper morphism f: X -> Spec O_K (already proved);
  * in Mathlib, proper maps are locally of finite type;
  * a locally finite-type scheme over a locally Noetherian base
    is locally Noetherian;
  * all its actual structure-sheaf stalks are Noetherian.

Thus the local Artinian/finite intersection theorem added in
FiniteCartierIntersectionArtinian can be instantiated without
an independent Noetherian-stalk hypothesis on the original
projective arithmetic surface.

The proper-intersection (zero-dimensional quotient) hypothesis is
NOT removed by this theorem; it requires distinct geometric
Cartier divisors meeting properly, not just different names.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves
open ArithCoh.Mumford.SurfaceCartierIntersection

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Noetherianity of the actual original curve total-space local
ring follows from projectivity over Spec O_K, not an arbitrary
`hNoetherian` assumption. -/
theorem projectiveCurve_stalk_noetherian
    (C : ProjectiveFlatRelativeCurve K) (x : C.X) :
    IsNoetherianRing (C.X.presheaf.stalk x) := by
  haveI : IsNoetherianRing (𝓞 K) := inferInstance
  haveI : IsLocallyNoetherian
      (Spec (CommRingCat.of (𝓞 K))) := inferInstance
  letI : IsProper C.f := C.proper
  haveI : LocallyOfFiniteType C.f := inferInstance
  haveI : IsLocallyNoetherian C.X :=
    LocallyOfFiniteType.isLocallyNoetherian C.f
  infer_instance

/-- The actual original projective surface's Cartier intersection
has finite length whenever the two-quotient is zero-dimensional.
No Noetherian-stalk hypothesis survives, nor an assumed finite
intersection length. -/
theorem projectiveCurve_cartier_length_ne_top_of_zeroDim
    (C : ProjectiveFlatRelativeCurve K) (x : C.X)
    (f g : C.X.presheaf.stalk x)
    (hProper : Ring.KrullDimLE 0
      ((C.X.presheaf.stalk x) ⧸
        intersectionIdeal (C.X.presheaf.stalk x) f g)) :
    finiteCartierIntersectionAt C.X x f g ≠ ⊤ := by
  letI : IsNoetherianRing (C.X.presheaf.stalk x) :=
    projectiveCurve_stalk_noetherian C x
  exact finiteCartierIntersectionAt_ne_top_of_zeroDim
    C.X x f g hProper

end ArithCoh.Faltings.Calculus
