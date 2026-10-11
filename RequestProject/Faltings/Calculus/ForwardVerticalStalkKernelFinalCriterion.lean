import RequestProject.Faltings.Calculus.ForwardAffineClosedImmersionStalkKernel
import RequestProject.Faltings.Calculus.ForwardVerticalFibreStalkArtinian
import Mathlib.RingTheory.Ideal.Maps

/-!
# Faltings 1984 §2 — exact residual H×V stalk comparison

The actual closed fibre immersion j:E_v→E has already been
identified with the localization of its ORIGINAL affine
vertical ideal v·Γ(E). That theorem is proved using the
pinned Mathlib affine-stalk arrow iso and the original
surjective-fibre map; no hKernel is an input.

The older numerical §2 producer needed

  originalHorizontalVertical_kernelBaseChangeCondition:
    ker(O_E,e→O_(E_v,z))
      = image(I_v(x)→O_E,e).

THIS module turns that formerly opaque condition into a precise
equivalence with the remaining source-Cartier statement:

  localization(image(I_v(x)→O_E,e))
    = localization(v·Γ(E)).

The equivalence is proved via the injectivity of the
ideal-map functor under the ACTUAL affine-stalk ring
equivalence. We do not assume the desired local
kernel identity or finite length to prove the equivalence.

This is a noncircular reduction of the final missing §2
H×V geometry to ideal-sheaf/stalk compatibility for the
VERTICAL surface divisor, not a new abstract number field
or a fabricated Riemann-Roch endpoint.

The precise remaining statement is geometric: prove the image
in O_E,e of the original surface-fibre ideal I_v(x) is
the stalk localization of v Γ(E). Mathlib's
IdealSheafData.comap/ker_fst_of_isClosedImmersion
and the original affine restriction germ are the route.

Lean WIP source; pinned compilation and #print axioms pending.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

/-- Equality of ideals can be checked after transport by a
RING EQUIVALENCE. No kernel or ideal equality is a premise.

The inverse implication is Mathlib's
`Ideal.comap_map_of_bijective`, not an assumption that
two arithmetic intersection multiplicities agree. -/
theorem ideal_eq_iff_map_ringEquiv
    {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I J : Ideal A) :
    I = J ↔ I.map e.toRingHom = J.map e.toRingHom := by
  constructor
  · intro h
    rw [h]
  · intro h
    have hBack :=
      congrArg (fun H : Ideal B => H.comap e.toRingHom) h
    simpa only [Ideal.comap_map_of_bijective _ e.bijective] using hBack

/-- The sole predecessor `hKernel` in the original finite
H×V arithmetic intersection contribution is EQUIVALENT to
the remaining ORIGINAL SURFACE IDEAL comparison in a
canonically produced localization.

The p and α in the existential conclusion are constructed
by `IsAffineOpen.arrowStalkMapIso` from the actual point z,
not externally chosen local equations or a numeric pairing. -/
theorem originalHorizontalVertical_kernelCondition_iff_verticalIdealLocalization
    {K : Type*} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    let j := (originalHorizontalCartierToBase C E).fiberι
      (originalFiniteBasePrime v)
    ∃ (p : PrimeSpectrum Γ(E.D, ⊤))
      (α : E.D.presheaf.stalk (j z) ≃+*
        Localization.AtPrime p.asIdeal),
      originalHorizontalVertical_kernelBaseChangeCondition C E v z ↔
        ((originalHorizontalVertical_localVerticalIdeal C E
          (originalFiniteBasePrime v) z).map
            ((E.ι.stalkMap ((E.ι ≫ C.f).fiberι
              (originalFiniteBasePrime v) z)).hom)).map
                α.toRingHom =
          (v.asIdeal.map (originalHorizontalGlobalBaseRingHom C E)).map
            (algebraMap Γ(E.D, ⊤)
              (Localization.AtPrime p.asIdeal)) := by
  obtain ⟨p, α, hGlobal⟩ :=
    originalHorizontalVertical_fibreStalkKernel_localizedBasePrime C E v z
  refine ⟨p, α, ?_⟩
  let j := (originalHorizontalCartierToBase C E).fiberι
    (originalFiniteBasePrime v)
  let J : Ideal (E.D.presheaf.stalk (j z)) :=
    (originalHorizontalVertical_localVerticalIdeal C E
      (originalFiniteBasePrime v) z).map
        ((E.ι.stalkMap ((E.ι ≫ C.f).fiberι
          (originalFiniteBasePrime v) z)).hom)
  change (RingHom.ker (j.stalkMap z).hom = J) ↔
    J.map α.toRingHom =
      (v.asIdeal.map (originalHorizontalGlobalBaseRingHom C E)).map
        (algebraMap Γ(E.D, ⊤)
          (Localization.AtPrime p.asIdeal))
  rw [ideal_eq_iff_map_ringEquiv α (RingHom.ker (j.stalkMap z).hom) J]
  exact ⟨fun h => h.symm.trans hGlobal,
    fun h => hGlobal.trans h.symm⟩

end ArithCoh.Faltings.Calculus
