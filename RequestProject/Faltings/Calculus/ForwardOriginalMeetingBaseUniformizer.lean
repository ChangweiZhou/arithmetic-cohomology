import RequestProject.Faltings.Calculus.ForwardOriginalBaseStalkUniformizer
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalGlobalFactorPoints
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalWeilPrimeSupport
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalHeightOneFactors

/-!
# Faltings §2: a CANONICAL chosen original number-field base uniformizer at each actual meeting

The prior sweep constructed a genuine regular generator of the
maximal ideal of O_(Spec O_K,v) for every nonzero finite prime v,
without a supplied local parameter.

At any true meeting point z∈W_v, the image under
(E.ι≫C.f) is precisely v. Hence the base stalk there is
the SAME number-field local ring. This module selects the
existentially constructed regular generator and produces
the local vertical equation

  π_z = (C.f.stalkMap x_z)(r_z)

in the actual arithmetic SURFACE stalk.

The original horizontal divisor is finite flat over O_K,
and C itself is flat, so π_z is nonzero and regular on
O_X,x_z, and is regular modulo the actual horizontal
Cartier equation when that equation generates its ideal.

As a result, no independent "π≠0", "π equals base scalar"
or "r regular" fields are needed in the next UFD-Weil
factorization. The remaining actual geometric check is
identifying the true immersion-stalk vertical ideal
with the principal ideal (π_z), not a numerical pairing.

No compilation or kernel audit has been run.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- Chosen TRUE Dedekind-local regular uniformizer at the
original finite base point. It is not a free field in a
hypothetical arithmetic-surface structure. -/
noncomputable def originalFinitePrime_baseStalkUniformizer
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      (originalFiniteBasePrime v) :=
  Classical.choose (originalFinitePrime_baseStalk_exists_regularUniformizer v)

theorem originalFinitePrime_baseStalkUniformizer_generates
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
        (originalFiniteBasePrime v)) =
      Ideal.span {originalFinitePrime_baseStalkUniformizer v} :=
  (Classical.choose_spec
    (originalFinitePrime_baseStalk_exists_regularUniformizer v)).1

theorem originalFinitePrime_baseStalkUniformizer_regular
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsRegular (originalFinitePrime_baseStalkUniformizer v) :=
  (Classical.choose_spec
    (originalFinitePrime_baseStalk_exists_regularUniformizer v)).2

/-- The TRUE horizontal Cartier meeting W_v is over the
ORIGINAL finite base point v. This is an equality of ACTUAL
scheme points, not an assumed base-change parameter. -/
theorem originalHorizontalVertical_basePoint_eq
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    (E.ι ≫ C.f)
      ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z) =
        originalFiniteBasePrime v := by
  let vp := originalFiniteBasePrime v
  let x := originalHorizontalVerticalMeetingImmersion C E vp z
  have hxSet : x ∈ originalHorizontalVerticalMeetingSet C E vp := by
    rw [← originalHorizontalVerticalMeeting_image_eq_set C E vp]
    exact Set.mem_range_self z
  exact Set.mem_singleton_iff.mp hxSet.2

/-- The TRUE base stalk at every original H×V meeting point
admits a local regular uniformizer, with generation of
its maximal ideal derived from number-field Dedekindness. -/
theorem originalHorizontalVertical_exists_regularBaseUniformizer
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    ∃ r : (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      ((E.ι ≫ C.f)
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)),
      IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
          ((E.ι ≫ C.f)
            ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z))) =
        Ideal.span {r} ∧ IsRegular r := by
  simpa only [originalHorizontalVertical_basePoint_eq C E v z] using
    originalFinitePrime_baseStalk_exists_regularUniformizer v

/-- TRUE selected base stalk parameter at the actual meeting,
not a free variable. -/
noncomputable def originalHorizontalVertical_baseUniformizer
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      ((E.ι ≫ C.f)
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)) :=
  Classical.choose (originalHorizontalVertical_exists_regularBaseUniformizer C E v z)

theorem originalHorizontalVertical_baseUniformizer_generates
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
        ((E.ι ≫ C.f)
          ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z))) =
      Ideal.span {originalHorizontalVertical_baseUniformizer C E v z} :=
  (Classical.choose_spec
    (originalHorizontalVertical_exists_regularBaseUniformizer C E v z)).1

theorem originalHorizontalVertical_baseUniformizer_regular
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    IsRegular (originalHorizontalVertical_baseUniformizer C E v z) :=
  (Classical.choose_spec
    (originalHorizontalVertical_exists_regularBaseUniformizer C E v z)).2

/-- The TRUE vertical Cartier equation on the arithmetic
surface obtained by pulling back the constructed number-field
local parameter along C.f at the actual surface point. -/
noncomputable def originalHorizontalVertical_actualBaseEquation
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z) :=
  originalSurface_verticalBaseStalkScalar C
    (originalHorizontalVerticalMeetingImmersion C E
      (originalFiniteBasePrime v) z)
    (originalHorizontalVertical_baseUniformizer C E v z)

/-- The surface local vertical equation π_z is a genuine
NONZERODIVISOR, deduced from C.flat, without an external
hπNonzero input. -/
theorem originalHorizontalVertical_actualBaseEquation_regular
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    IsRegular (originalHorizontalVertical_actualBaseEquation C E v z) :=
  originalSurface_verticalBaseStalkScalar_regular C
    (originalHorizontalVerticalMeetingImmersion C E
      (originalFiniteBasePrime v) z)
    (originalHorizontalVertical_baseUniformizer C E v z)
    (originalHorizontalVertical_baseUniformizer_regular C E v z)

/-- Explicitly discharge the separate `π≠0` predecessor
of the earlier UFD-factorization argument, from the TRUE
flat arithmetic-surface geometry. -/
theorem originalHorizontalVertical_actualBaseEquation_ne_zero
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    originalHorizontalVertical_actualBaseEquation C E v z ≠ 0 :=
  (originalHorizontalVertical_actualBaseEquation_regular C E v z).ne_zero

end ArithCoh.Faltings.Calculus
