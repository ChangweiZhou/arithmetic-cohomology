import RequestProject.Faltings.Calculus.ForwardGeometricCartierMeeting
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Faltings 1984 §2: original horizontal divisor × vertical prime fibre

Earlier `ForwardGenericDisjointCartierSupport` establishes finite crossings
of TWO relative finite-flat Cartier divisors with disjoint generic fibres.
A vertical fibre of an arithmetic surface is generally NOT finite-flat
over the base. The horizontal-versus-vertical pairing therefore needs a
different producer, not a relabelled horizontal/horizontal result.

This file uses the existing DRR `RelEffCartierDivisor C.f` directly:
  E.ι : E.D -> X,   e := E.ι ≫ C.f : E.D -> Spec(O_K).

By the genuine DRR record, e is a FINITE morphism. Thus for EVERY
base point v, including the original vertical finite primes,
the actual scheme-theoretic fibre e.fiber(v) is Artinian and has
finitely many points (existing Mathlib finite/quasi-finite theorems).
Its canonical map into X has image EXACTLY

  range(E.ι) ∩ (C.f)^{-1}({v}),

the original horizontal-divisor/vertical-fibre intersection support.
The finite point set is consequently CONSTRUCTED from source geometry,
without hypotheses asserting a generic-fibre disjointness, a
zero-dimensional intersection, an arbitrary finite index or a
bad-base scalar.

This is support geometry, NOT the full original local
intersection-multiplicity formula, which will require the actual
vertical-fibre Cartier ideal, special-fibre component multiplicities
and adjunction. No imaginary Green term or numeric pairing is used.

SOURCE DRAFT ONLY. Narrow pinned Lean typecheck/kernel audit pending.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The ACTUAL finite morphism of the original horizontal Cartier
subscheme to the arithmetic base, already included in the DRR data. -/
noncomputable def originalHorizontalCartierToBase
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    E.D ⟶ Spec (CommRingCat.of (𝓞 K)) :=
  E.ι ≫ C.f

/-- The original relative effective Cartier model supplies genuine
finiteness; no new geometric `IsFinite` assumption is needed. -/
theorem originalHorizontalCartierToBase_isFinite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    IsFinite (originalHorizontalCartierToBase C E) := by
  change IsFinite (E.ι ≫ C.f)
  infer_instance

/-- Original finite-place vertical prime as a point of Spec(O_K),
constructed from the genuine nonzero prime ideal in Mathlib's
Dedekind-domain height-one spectrum. -/
noncomputable def originalFiniteBasePrime
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Spec (CommRingCat.of (𝓞 K)) :=
  ⟨v.asIdeal, v.isPrime⟩

/-- The actual scheme-theoretic meeting of E with a base fibre,
not a manually chosen point set. -/
noncomputable abbrev originalHorizontalVerticalMeetingScheme
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) : Scheme :=
  (originalHorizontalCartierToBase C E).fiber v

/-- The actual map from this meeting into the original surface:
fibre inclusion into E, followed by the already constructed
horizontal effective Cartier immersion. -/
noncomputable def originalHorizontalVerticalMeetingImmersion
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    originalHorizontalVerticalMeetingScheme C E v ⟶ C.X :=
  (originalHorizontalCartierToBase C E).fiberι v ≫ E.ι

/-- The genuine source finite divisor has finite fibres by Mathlib,
so its vertical-place meeting is an Artinian scheme, including at
places of bad reduction. No `topologicalKrullDim` or generic
disjointness is a premise. -/
theorem originalHorizontalVerticalMeeting_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    Finite (originalHorizontalVerticalMeetingScheme C E v) := by
  letI : IsFinite (originalHorizontalCartierToBase C E) :=
    originalHorizontalCartierToBase_isFinite C E
  letI : IsArtinianScheme
      (originalHorizontalVerticalMeetingScheme C E v) := inferInstance
  infer_instance

/-- The surface intersection of the original horizontal divisor
and the whole vertical fibre at v, defined solely by genuine
scheme points and the existing arithmetic structure morphism. -/
def originalHorizontalVerticalMeetingSet
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) : Set C.X :=
  Set.range E.ι ∩ C.f ⁻¹' ({v} : Set (Spec (CommRingCat.of (𝓞 K))))

/-- ACTUAL GEOMETRIC SUPPORT EQUALITY: the fibre product point image
agrees with the horizontal divisor's original image intersected
with the vertical fibre of the arithmetic morphism. This is derived
from Mathlib's `Scheme.Hom.range_fiberι` and a set image/preimage
identity; no support identification is assumed. -/
theorem originalHorizontalVerticalMeeting_image_eq_set
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    Set.range (originalHorizontalVerticalMeetingImmersion C E v) =
      originalHorizontalVerticalMeetingSet C E v := by
  change
    Set.range ((E.ι ≫ C.f).fiberι v ≫ E.ι) =
      Set.range E.ι ∩ C.f ⁻¹' {v}
  calc
    Set.range ((E.ι ≫ C.f).fiberι v ≫ E.ι) =
        E.ι '' Set.range ((E.ι ≫ C.f).fiberι v) := by
          simp [Set.range_comp]
    _ = E.ι '' ((E.ι ≫ C.f) ⁻¹' {v}) := by
      rw [Scheme.Hom.range_fiberι]
    _ = E.ι '' (E.ι ⁻¹' (C.f ⁻¹' {v})) := by
      have hPreimage :
          ((E.ι ≫ C.f) ⁻¹' ({v} : Set (Spec (CommRingCat.of (𝓞 K))))) =
            E.ι ⁻¹' (C.f ⁻¹' {v}) := by
        ext z
        simp only [Set.mem_preimage, Scheme.Hom.comp_apply]
      rw [hPreimage]
    _ = Set.range E.ι ∩ C.f ⁻¹' {v} :=
      Set.image_preimage_eq_range_inter

/-- The horizontal divisor meets EVERY fixed vertical base fibre
in finitely many original surface points. This is a DERIVED
consequence of the genuine source finite morphism. -/
theorem originalHorizontalVerticalMeeting_set_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    (originalHorizontalVerticalMeetingSet C E v).Finite := by
  letI : Finite (originalHorizontalVerticalMeetingScheme C E v) :=
    originalHorizontalVerticalMeeting_finite C E v
  have h : (Set.range (originalHorizontalVerticalMeetingImmersion C E v)).Finite :=
    Set.finite_range _
  rw [originalHorizontalVerticalMeeting_image_eq_set] at h
  exact h

/-- The FINSET of original vertical-fibre intersection points is
constructed from the actual scheme and proven finite, rather than
supplied as a new point-index instance. -/
noncomputable def originalHorizontalVerticalMeeting_support
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) : Finset C.X :=
  (originalHorizontalVerticalMeeting_set_finite C E v).toFinset

theorem originalHorizontalVerticalMeeting_support_coe
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    (originalHorizontalVerticalMeeting_support C E v : Set C.X) =
      Set.range E.ι ∩ C.f ⁻¹' {v} := by
  exact Set.Finite.coe_toFinset
    (originalHorizontalVerticalMeeting_set_finite C E v)

end ArithCoh.Faltings.Calculus
