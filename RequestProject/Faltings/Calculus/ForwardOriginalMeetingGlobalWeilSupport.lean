import RequestProject.Faltings.Calculus.ForwardOriginalVerticalGlobalComponentSupport
import RequestProject.Faltings.Calculus.ForwardOriginalGlobalWeilPointBridge
import RequestProject.Faltings.Calculus.ForwardOriginalMeetingBaseUniformizer
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Basic

/-!
# Faltings §2 — finite GLOBAL Weil support of vertical components MEETING the original E

Prior work shows that, at each true original crossing z of the
horizontal relative effective Cartier divisor E with the
vertical fibre X_v, local height-one primes containing the
original base-uniformizer equation map to FINITELY MANY
genuine points y of the arithmetic surface X. Every such
point is a GLOBAL codimension-one point by the newly
constructed stalk-localization dimension equivalence.

This file takes the FINITE UNION of those sets over the
TRUE finite scheme-theoretic intersection
  W_v = (E.ι≫C.f).fiber(v).

The resulting E-dependent set is a finite subset of
the EXISTING source-wide Weil point type
  section1HeightOnePoint C.X.

Every member is proved to lie above v in the ORIGINAL
arithmetic structure morphism C.f. No synthetic divisor
prime labels, arbitrary finite index or assumed support
equality occur.

IMPORTANT MATHEMATICAL SCOPE:
These are the vertical components that MEET the chosen
horizontal divisor E, NOT necessarily EVERY irreducible
component of X_v. A section may miss components of a
reducible special fibre. This finite set is the right
support for the ACTUAL H×V intersection computation,
but must not be silently relabelled as the entire
vertical Weil divisor of X_v.

The genuine extra model condition is that the surface
stalks at the finite crossing points are integral UFDs.
Projective flatness alone does not imply that.

Lean SOURCE DRAFT; no compilation/kernel verification.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- The GLOBAL section1-height-one Weil points that
represent vertical irreducible components through at
least one point of the actual original meeting E∩X_v.
This is a SET OF EXISTING SCHEME CODIMENSION-ONE
POINTS, not an arbitrary finite component-index list. -/
def originalHorizontalVertical_meetingGlobalWeilSupport
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Set (section1HeightOnePoint C.X) :=
  ⋃ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
    (Subtype.val : section1HeightOnePoint C.X → C.X) ⁻¹'
      (originalSurface_verticalHeightOneGlobalPointSet C
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z)
        (originalHorizontalVertical_actualBaseEquation C E v z))

/-- Each true original H×V crossing contributes finitely
many genuine height-one global surface points; their union
over the already proved finite meeting scheme is FINITE.
No additional choice of a component Fintype is made. -/
theorem originalHorizontalVertical_meetingGlobalWeilSupport_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [∀ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      IsDomain (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))]
    [∀ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      UniqueFactorizationMonoid (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))] :
    (originalHorizontalVertical_meetingGlobalWeilSupport C E v).Finite := by
  classical
  let W := originalHorizontalVerticalMeetingScheme C E
    (originalFiniteBasePrime v)
  letI : Finite W :=
    originalHorizontalVerticalMeeting_finite C E
      (originalFiniteBasePrime v)
  letI : Fintype W := Fintype.ofFinite _
  unfold originalHorizontalVertical_meetingGlobalWeilSupport
  apply Set.finite_iUnion
  intro z
  have hz :=
    originalHorizontalVertical_heightOneGlobalPoints_finite
      C E v z
  exact hz.preimage (Subtype.val_injective.injOn _)

/-- Every height-one global Weil component in the
finite E-visible support really maps to the requested
nonzero finite base prime v. This is derived pointwise
from the original base-uniformizer stalk square,
then propagated through the honest finite union. -/
theorem originalHorizontalVertical_meetingGlobalWeilSupport_overPrime
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (y : section1HeightOnePoint C.X)
    (hy :
      y ∈ originalHorizontalVertical_meetingGlobalWeilSupport C E v) :
    C.f y.1 = originalFiniteBasePrime v := by
  classical
  unfold originalHorizontalVertical_meetingGlobalWeilSupport at hy
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hy
  exact (originalHorizontalVertical_heightOneGlobalPoints_supported
    C E v z hz).1

/-- The constructed global component support has a genuine
finite-set presentation INSIDE THE EXISTING WEIL INDEX.
This is a derived `Finset` with no arbitrary list of
component labels and no supplied support cardinality. -/
noncomputable def originalHorizontalVertical_meetingGlobalWeilFinset
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [∀ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      IsDomain (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))]
    [∀ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      UniqueFactorizationMonoid (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))] :
    Finset (section1HeightOnePoint C.X) :=
  (originalHorizontalVertical_meetingGlobalWeilSupport_finite
    C E v).toFinset

end ArithCoh.Faltings.Calculus
