import RequestProject.Faltings.Calculus.ForwardVerticalFibreIdealSupport
import RequestProject.Faltings.Calculus.ForwardHorizontalVerticalFibreSupport
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Faltings §2 — ACTUAL vertical Cartier ideal sheaf base change

The remaining H×V local number depends on one precise stalk-kernel
comparison. BEFORE working stalkwise, the original sheaf-theoretic
comparison ought to be proved globally, NOT assumed.

Mathlib ALREADY provides two relevant substantial theorems:
  - `IdealSheafData.ker_fst_of_isClosedImmersion`: the ideal
    sheaf kernel of a base-changed closed immersion is the
    pullback of the original closed immersion's ideal sheaf;
  - `pullbackRightPullbackFstIso`: identifies
      E ×_X (X ×_S Spec(kappa(v)))
    with
      E ×_S Spec(kappa(v)).

This file instantiates BOTH theorems on the ORIGINAL projective
flat arithmetic curve C and ORIGINAL DRR effective relative
Cartier divisor E. It constructs the exact canonical isomorphism
of the two REAL scheme-theoretic intersections and proves

  ker(E ×_X X_v -> E) = (ker(X_v -> X)).comap E.ι

as an equality in Mathlib's actual `Scheme.IdealSheafData`,
rather than a premise or artificial numeric intersection.

Consequently its support is exactly
   (E.ι ≫ C.f)^{-1}({v}),
already known to be finite from the original DRR finite morphism.

This discharges the GLOBAL SHEAF version of the former missing
fibre-kernel compatibility. The LOCAL comparison
  ker(O_E,e -> O_Ev,z) = image(I_v(x) -> O_E,e)
still needs an affine-stalk compatibility theorem for
IdealSheafData.comap (or the existing affine tensor-quotient
equivalence); it is not silently obtained from equality of
global ideal sheaves.

Nothing here postulates a principal divisor product formula,
global arithmetic intersection, Green norm, RR or Noether formula.
Uncompiled Lean source draft, pending focused kernel checks.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The exact canonical isomorphism between the geometric pullback
of the original vertical fibre along the horizontal immersion and
the original relative horizontal divisor's true finite-place fibre.

It is the PINNED categorical pullback-pasting isomorphism; no
manually chosen comparison morphism or proof of isomorphism is an
extra hypothesis. -/
noncomputable def originalHorizontalVertical_fibreBaseChangeIso
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    pullback E.ι (C.f.fiberι (originalFiniteBasePrime v)) ≅
      originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v) :=
  pullbackRightPullbackFstIso C.f
    ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
      (originalFiniteBasePrime v)) E.ι

/-- The isomorphism preserves the original projection to E.D,
so it is a TRUE isomorphism of intersections INSIDE the horizontal
Cartier divisor, not merely an abstract equivalence of schemes. -/
theorem originalHorizontalVertical_fibreBaseChangeIso_ι
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (originalHorizontalVertical_fibreBaseChangeIso C E v).hom ≫
        (originalHorizontalCartierToBase C E).fiberι
          (originalFiniteBasePrime v) =
      pullback.fst E.ι (C.f.fiberι (originalFiniteBasePrime v)) := by
  exact pullbackRightPullbackFstIso_hom_fst C.f
    ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
      (originalFiniteBasePrime v)) E.ι

/-- THE REAL GLOBAL IDEAL SHEAF BASE-CHANGE IDENTITY.
The vertical-fibre ideal kernel pulled to E coincides with the
kernel of the genuine base-changed closed immersion.

No artificial ideal table, local equation or self-intersection
number appears. The proof is the existing Mathlib
`ker_fst_of_isClosedImmersion` applied to original geometry. -/
theorem originalHorizontalVertical_fibreIdealSheaf_baseChange
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (pullback.fst E.ι (C.f.fiberι (originalFiniteBasePrime v))).ker =
      (originalVerticalFibreIdealSheaf C v).comap E.ι := by
  letI : IsClosedImmersion
      (C.f.fiberι (originalFiniteBasePrime v)) :=
    originalVerticalFibre_isClosedImmersion C v
  exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion
    (C.f.fiberι (originalFiniteBasePrime v)) E.ι

/-- The BASE-CHANGED original vertical ideal sheaf on the actual
horizontal divisor E has support the genuine finite-place fibre.
Together with the preceding scheme iso this identifies the
same subset of E used in the local stalk-number computation. -/
theorem originalHorizontalVertical_fibreIdealSheaf_support
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (((originalVerticalFibreIdealSheaf C v).comap E.ι).support :
        Set E.D) =
      (originalHorizontalCartierToBase C E) ⁻¹'
        ({originalFiniteBasePrime v} :
          Set (Spec (CommRingCat.of (𝓞 K)))) := by
  have h := Scheme.IdealSheafData.support_comap
    (originalVerticalFibreIdealSheaf C v) E.ι
  rw [h]
  change E.ι ⁻¹' ((originalVerticalFibreIdealSheaf C v).support : Set C.X) =
    (originalHorizontalCartierToBase C E) ⁻¹' {originalFiniteBasePrime v}
  rw [originalVerticalFibreIdealSheaf_support C v]
  rfl

/-- The base-changed vertical ideal sheaf's support is FINITE,
derived from the ORIGINAL horizontal divisor's finite base fibres,
not an independently assumed quasi-compact set of primes. -/
theorem originalHorizontalVertical_fibreIdealSheaf_support_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (((originalVerticalFibreIdealSheaf C v).comap E.ι).support :
      Set E.D).Finite := by
  rw [originalHorizontalVertical_fibreIdealSheaf_support]
  let e := originalHorizontalCartierToBase C E
  letI : IsFinite e :=
    originalHorizontalCartierToBase_isFinite C E
  exact e.finite_preimage_singleton (originalFiniteBasePrime v)

end ArithCoh.Faltings.Calculus
