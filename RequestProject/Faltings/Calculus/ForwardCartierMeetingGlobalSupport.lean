import RequestProject.Faltings.Calculus.ForwardGenericDisjointCartierSupport
import RequestProject.Faltings.Calculus.ForwardOriginalCartierIdealSupport
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Faltings 1984 §2: ACTUAL finite crossing set = intrinsic ideal-sheaf support

The prior forward work constructed two separate objects:
 (i) the actual scheme-theoretic fibre-product intersection
       W = E.D ×_X F.D -> X,
 (ii) the intrinsic global Cartier ideal sheaf sum
       (E.ι.ker ⊔ F.ι.ker) : X.IdealSheafData.

Their SET-THEORETIC supports were not yet identified; without that
identification, an arbitrary separately chosen intersection-point
table would still be a possible source of proof gaps.

Mathlib's ALREADY PROVED `Scheme.Pullback.range_fst_comp` gives
  range(W -> X) = range(E.ι) ∩ range(F.ι).
Mathlib's ALREADY PROVED `IdealSheafData.support_sup` and
`Scheme.Hom.support_ker` give
  support(E.ι.ker + F.ι.ker) = range(E.ι) ∩ range(F.ι).

Therefore the two ORIGINAL geometric sets are exactly equal.
Moreover, when E,F have disjoint generic fibre, the prior
Zariski/Dedekind producer makes this common set FINITE, with
NO zero-dimensionality, artificial finite index, supplied bad
integer, or separately assumed support-identification equality.

This is an actual original-geometric §2 step; it does not
construct height-one Weil-to-Cartier for ALL primes, local length
regularity, diagonal self-intersection or archimedean Green metric.
No arithmetic RR/Hodge/Noether identity is assumed.

Narrow source-only proof, pinned Lean/kernel audit pending.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Actual scheme-theoretic Cartier intersection maps to exactly
the set intersection of the two original divisor supports.
Not a condition on the input `RelEffCartierDivisor`. -/
theorem originalCartierMeeting_image_eq_support_inter
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) :
    Set.range (originalCartierIntersectionImmersion C E F) =
      Set.range E.ι ∩ Set.range F.ι := by
  exact Scheme.Pullback.range_fst_comp E.ι F.ι

/-- The scheme-theoretic finite intersection point image and
the support of the ORIGINAL two divisor ideal-sheaf sum coincide.
The global ideal sheaves themselves are built from E.ι.ker,F.ι.ker. -/
theorem originalCartierMeeting_image_eq_intrinsicIdealSupport
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) :
    Set.range (originalCartierIntersectionImmersion C E F) =
      (((originalRelativeCartierIdealSheaf C E) ⊔
        (originalRelativeCartierIdealSheaf C F)).support : Set C.X) := by
  rw [originalCartierMeeting_image_eq_support_inter]
  exact (originalRelativeCartierIdealSheaf_meeting_support C E F).symm

/-- When the original Cartier divisors meet nowhere above the
generic base prime, the support of their ACTUAL intrinsic
scheme-theoretic ideal-sheaf sum is finite. No separate finite
support hypothesis, discrete-topology premise or hZeroDim. -/
theorem originalCartierMeeting_intrinsicIdealSupport_finite_of_genericDisjoint
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hGeneric : originalCartierMeetingGenericDisjoint C E F) :
    (((originalRelativeCartierIdealSheaf C E) ⊔
      (originalRelativeCartierIdealSheaf C F)).support : Set C.X).Finite := by
  rw [← originalCartierMeeting_image_eq_intrinsicIdealSupport C E F]
  exact originalCartierMeeting_image_finite_of_genericDisjoint C E F hGeneric

/-- The exact FINSET of closed original surface intersection points
is now produced directly from the original Cartier ideal-sheaf
support. The result is independent of any list of local equations. -/
noncomputable def originalCartierMeeting_intrinsicIdealFiniteSet
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hGeneric : originalCartierMeetingGenericDisjoint C E F) :
    Finset C.X :=
  (originalCartierMeeting_intrinsicIdealSupport_finite_of_genericDisjoint
    C E F hGeneric).toFinset

theorem originalCartierMeeting_intrinsicIdealFiniteSet_coe
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hGeneric : originalCartierMeetingGenericDisjoint C E F) :
    (originalCartierMeeting_intrinsicIdealFiniteSet C E F hGeneric : Set C.X) =
      ((originalRelativeCartierIdealSheaf C E ⊔
        originalRelativeCartierIdealSheaf C F).support : Set C.X) := by
  exact Set.Finite.coe_toFinset
    (originalCartierMeeting_intrinsicIdealSupport_finite_of_genericDisjoint
      C E F hGeneric)

end ArithCoh.Faltings.Calculus
