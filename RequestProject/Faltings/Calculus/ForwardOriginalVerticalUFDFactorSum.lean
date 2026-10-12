import RequestProject.Faltings.Calculus.ForwardOriginalVerticalComponentLocalLength
import RequestProject.Faltings.Calculus.ForwardVerticalPrimeUFDFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-!
# Faltings §2: the ORIGINAL surface's vertical Cartier prime splits under actual UFD geometry

The previous forward module's input
  π = unit × product_i t_i^m_i
is now *produced* from the actual local ring when it is an
integral UFD. This is the familiar mathematical reduction
from local regular arithmetic-surface geometry to the
height-one Weil divisor with multiplicities.

At a real meeting point z of the DRR relative horizontal
Cartier divisor E with the true arithmetic vertical fibre v,
we use:
- the two ACTUAL immersion stalk ideals on O_(X,x_z);
- the original uniformizer r of the base local ring;
- the true DRR flat structure to show π is a
  nonzerodivisor modulo the horizontal equation e;
- Mathlib UFD factorization of π in O_(X,x_z), assuming the
  genuine surface stalk is an integral UFD.

Consequently there EXISTS a finite multiset of IRREDUCIBLE
local equations t with

  length_(O_X,x) O_X,x/(I_E+I_v)
     = sum_(t, multiplicities) length_(O_X,x) O_X,x/(e,t).

Unlike a theorem with a supplied factorization chart, this
source-specific conclusion PRODUCES that chart algebraically.
It does not yet identify the irreducible factors with global
scheme codimension-one component labels or prove regular
local rings are UFD in the pinned Mathlib: those are precise
remaining geometric predecessors.

No final intersection number, hKernel, surface RR, or Green
normalization appears as an input. Lean source WIP.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.Mumford.SurfaceCartierIntersection

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- For a genuine original H×V meeting point whose LOCAL SURFACE
RING is a UFD, flatness of the original horizontal divisor and
UFD factorization produce the exact finite multiset of
irreducible equations and the corresponding equality of real
scheme-theoretic module lengths.

No component factorization or local intersection length is
inserted as an assumption. -/
theorem originalHorizontalVertical_localLength_eq_UFDfactorSum
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v))
    [IsDomain (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z))]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z))]
    (h π : C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z))
    (r : (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      ((E.ι ≫ C.f)
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)))
    (hr : IsRegular r)
    (hHorizontal :
      RingHom.ker (E.ι.stalkMap
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)).hom =
      firstIdeal
        (C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E
            (originalFiniteBasePrime v) z)) h)
    (hVertical :
      originalHorizontalVertical_localVerticalIdeal C E
        (originalFiniteBasePrime v) z =
      firstIdeal
        (C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E
            (originalFiniteBasePrime v) z)) π)
    (hπBase :
      (E.ι.stalkMap
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)).hom π =
      ((E.ι ≫ C.f).stalkMap
        ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v) z)).hom r)
    (hπNonzero : π ≠ 0) :
    ∃ f : Multiset (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z)),
      (∀ t ∈ f, Irreducible t) ∧
      originalHorizontalVertical_localIntersectionLength C E
        (originalFiniteBasePrime v) z =
        (f.map (fun t =>
          finiteCartierIntersectionLength
            (C.X.presheaf.stalk
              (originalHorizontalVerticalMeetingImmersion C E
                (originalFiniteBasePrime v) z)) h t)).sum := by
  let vp := originalFiniteBasePrime v
  let ez : E.D := (E.ι ≫ C.f).fiberι vp z
  let A := C.X.presheaf.stalk (E.ι ez)
  have hπRegular :
      IsRegular (Ideal.Quotient.mk (firstIdeal A h) π) :=
    originalHorizontal_baseUniformizer_regular_modCartier
      C E ez h π r hr hHorizontal hπBase
  obtain ⟨f, hIrreducible, hLength⟩ :=
    finiteCartierIntersectionLength_UFD_factors h π hπNonzero hπRegular
  refine ⟨f, hIrreducible, ?_⟩
  have hPair :
      firstIdeal A h ⊔ firstIdeal A π =
        intersectionIdeal A h π := by
    simp only [firstIdeal, intersectionIdeal, Ideal.span_insert]
  unfold originalHorizontalVertical_localIntersectionLength
  change Module.length A
    (A ⧸ (RingHom.ker (E.ι.stalkMap ez).hom ⊔
      originalHorizontalVertical_localVerticalIdeal C E vp z)) = _
  rw [hHorizontal, hVertical, hPair]
  exact hLength

end ArithCoh.Faltings.Calculus
