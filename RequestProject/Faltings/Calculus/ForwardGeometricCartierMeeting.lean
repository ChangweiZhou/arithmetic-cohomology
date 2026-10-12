import RequestProject.Faltings.Calculus.ForwardFiniteClosedIntersectionSupport
import RequestProject.Faltings.Calculus.ForwardCartierIdealReverseGlue
import RequestProject.DRR.Divisor.Insertion

/-!
# Faltings 1984 forward §2: the ACTUAL meeting of two Cartier subschemes

This reuses the shared DRR geometric `RelEffCartierDivisor` — NO new
divisor/immersion theory. Given two actual relative effective Cartier
divisors E and F on the original projective arithmetic curve C:

* their scheme-theoretic intersection is the ACTUAL fiber product
  E.D ×_C.X F.D;
* its morphism back to C.X is a CLOSED IMMERSION by the preexisting
  Mathlib base-change theorem for closed immersions;
* IF this intersection is zero-dimensional, projectivity and
  Noetherianity prove its points form a FINITE type and a FINITE
  subset of the original surface (ForwardFiniteClosedIntersectionSupport);
* with that geometrically produced finite point type, the existing
  intrinsic Cartier-ideal residue kernel can be evaluated, without
  a user-supplied arbitrary finite stalk index.

This does not postulate or prove that any two distinct divisors always
meet properly: two divisors can share a component, so the actual
zero-dimensionality remains explicit. It also does not identify
the finite-flat divisor ideal sheaves with arbitrary height-one Weil
prime ideals, nor prove the diagonal adjunction/Green metric.

SOURCE DRAFT only. Keep outside umbrella imports until focused Lean
typechecking/axiom checks.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Original scheme-theoretic intersection of two existing
finite-flat effective Cartier subschemes, not an arbitrary set. -/
noncomputable abbrev originalCartierIntersectionScheme
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) : Scheme :=
  pullback E.ι F.ι

/-- Its original geometric map to the arithmetic surface. -/
noncomputable def originalCartierIntersectionImmersion
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) :
    originalCartierIntersectionScheme C E F ⟶ C.X :=
  pullback.fst E.ι F.ι ≫ E.ι

/-- The intersection is an ACTUAL closed subscheme of C.X.
Closure is DERIVED by base change and composition, not required as
another geometric proof field. -/
instance originalCartierIntersection_isClosedImmersion
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) :
    IsClosedImmersion (originalCartierIntersectionImmersion C E F) := by
  letI : IsClosedImmersion (pullback.fst E.ι F.ι) := inferInstance
  unfold originalCartierIntersectionImmersion
  infer_instance

/-- If the genuine intersection scheme is zero-dimensional, it has
finitely many original scheme points. No finite index is assumed. -/
theorem originalCartierIntersection_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hZeroDim : topologicalKrullDim
      (originalCartierIntersectionScheme C E F) ≤ 0) :
    Finite (originalCartierIntersectionScheme C E F) :=
  projectiveCurve_closed_zeroDim_finite C
    (originalCartierIntersectionImmersion C E F) hZeroDim

/-- Its geometric image in the source arithmetic surface has
finite support, not a chosen finite list of closed points. -/
theorem originalCartierIntersection_image_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hZeroDim : topologicalKrullDim
      (originalCartierIntersectionScheme C E F) ≤ 0) :
    (Set.range (originalCartierIntersectionImmersion C E F)).Finite :=
  projectiveCurve_closed_zeroDim_image_finite C
    (originalCartierIntersectionImmersion C E F) hZeroDim

/-- Produce an exact finite set of geometric intersection points
from the actual two Cartier subschemes. -/
noncomputable def originalCartierIntersection_support
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hZeroDim : topologicalKrullDim
      (originalCartierIntersectionScheme C E F) ≤ 0) :
    Finset C.X :=
  projectiveCurve_closed_zeroDim_support C
    (originalCartierIntersectionImmersion C E F) hZeroDim

theorem originalCartierIntersection_support_coe
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hZeroDim : topologicalKrullDim
      (originalCartierIntersectionScheme C E F) ≤ 0) :
    (originalCartierIntersection_support C E F hZeroDim : Set C.X) =
      Set.range (originalCartierIntersectionImmersion C E F) :=
  projectiveCurve_closed_zeroDim_support_coe C
    (originalCartierIntersectionImmersion C E F) hZeroDim

end ArithCoh.Faltings.Calculus
