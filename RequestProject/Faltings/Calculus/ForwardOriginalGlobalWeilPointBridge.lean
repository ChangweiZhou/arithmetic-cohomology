import RequestProject.Faltings.Calculus.ForwardOriginalStalkPrimeLocalization
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalHeightOneFactors
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalGlobalFactorPoints
import RequestProject.Faltings.Calculus.Section1SurfaceGeometryReverse

/-!
# Faltings §1→§2: genuine local vertical prime -> EXISTING global Weil-divisor index

The previous module derived the actual equivalence
    O_(X,y) ≃ (O_(X,x))_P,
where y := X.fromSpecStalk_x(P).
It followed that ringKrullDim(O_(X,y)) = height(P).

The EXISTING Faltings reverse sweep's genuine codimension-one
index was already defined as
    section1HeightOnePoint X :=
       { y : X // ringKrullDim(O_(X,y)) = 1 }.

Here we construct an element of that LITERAL EXISTING type
from any original height-one local prime P, rather than
creating a new divisor-component index with an assumed
numerical degree. In particular an irreducible local UFD
factor t produces a true reverse-sweep Weil point.

All maps below use original X=C.X and the ACTUAL canonical
Spec(O_(X,x))→X. The only UFD requirement appears when
the input is an irreducible local element rather than an
already proven height-one prime.

This is the structural forward/reverse meeting for the
finite vertical component index. No global pairing, metric,
Euler characteristic, or RR identity is passed as a
hypothesis or claimed.

Lean source-only draft; compilation intentionally skipped.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- The EXACT reverse Faltings §1 height-one point type
constructed from an actual prime ideal in the ORIGINAL
surface stalk with proven height one. -/
noncomputable def originalSurface_localPrime_toSection1HeightOne
    (C : ProjectiveFlatRelativeCurve K)
    (x : C.X)
    (P : PrimeSpectrum (C.X.presheaf.stalk x))
    (hP : P.asIdeal.height = 1) :
    section1HeightOnePoint C.X :=
  ⟨surfaceStalkPrime_globalPoint C.X x P,
    originalSurface_globalPrime_heightOne C.X x P hP⟩

/-- The underlying scheme point of the canonical
reverse-sweep index is the genuine fromSpecStalk image. -/
theorem originalSurface_localPrime_toSection1HeightOne_val
    (C : ProjectiveFlatRelativeCurve K)
    (x : C.X)
    (P : PrimeSpectrum (C.X.presheaf.stalk x))
    (hP : P.asIdeal.height = 1) :
    (originalSurface_localPrime_toSection1HeightOne C x P hP).1 =
      surfaceStalkPrime_globalPoint C.X x P :=
  rfl

/-- On a fixed original scheme stalk, different height-one
primes cannot map to the same GLOBAL Weil point. This
comes from the pinned canonical preimmersion, not a
hypothetical injective prime-label map. -/
theorem originalSurface_localPrime_toSection1HeightOne_injective
    (C : ProjectiveFlatRelativeCurve K)
    (x : C.X)
    (P Q : PrimeSpectrum (C.X.presheaf.stalk x))
    (hP : P.asIdeal.height = 1)
    (hQ : Q.asIdeal.height = 1)
    (h :
      originalSurface_localPrime_toSection1HeightOne C x P hP =
      originalSurface_localPrime_toSection1HeightOne C x Q hQ) :
    P = Q := by
  apply surfaceStalkPrime_globalPoint_injective C.X x
  exact congrArg Subtype.val h

/-- In a genuine integral-UFD original surface stalk,
an irreducible vertical local equation t now determines
a TRUE GLOBAL codimension-one point of C.X in the
EXISTING Faltings reverse-sweep index type. -/
noncomputable def originalSurface_irreducibleFactor_toSection1HeightOne
    (C : ProjectiveFlatRelativeCurve K)
    (x : C.X)
    [IsDomain (C.X.presheaf.stalk x)]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk x)]
    (t : C.X.presheaf.stalk x)
    (ht : Irreducible t) :
    section1HeightOnePoint C.X :=
  originalSurface_localPrime_toSection1HeightOne C x
    ⟨Ideal.span {t},
      (Ideal.span_singleton_prime
        (I := (⊥ : Ideal (C.X.presheaf.stalk x))) ht.ne_zero).mpr
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp ht)⟩
    (originalSurface_irreducibleVerticalFactor_heightOne C x t ht)

/-- The constructed global height-one point is literally
the previously produced true global scheme point of t.
Thus no compatibility of independent Weil-label systems
must be postulated. -/
theorem originalSurface_irreducibleFactor_toSection1HeightOne_val
    (C : ProjectiveFlatRelativeCurve K)
    (x : C.X)
    [IsDomain (C.X.presheaf.stalk x)]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk x)]
    (t : C.X.presheaf.stalk x)
    (ht : Irreducible t) :
    (originalSurface_irreducibleFactor_toSection1HeightOne
      C x t ht).1 =
    originalSurface_irreducibleFactorGlobalPoint C x t ht :=
  rfl

end ArithCoh.Faltings.Calculus
