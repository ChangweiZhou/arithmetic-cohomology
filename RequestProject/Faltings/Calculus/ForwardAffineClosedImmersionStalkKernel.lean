import RequestProject.Faltings.Calculus.ForwardOriginalVerticalAffineIdeal
import RequestProject.Faltings.Calculus.ForwardVerticalAffineLocalizedKernel
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Ideal.Maps

/-!
# Faltings §2 — actual affine closed immersion: global kernel -> stalk kernel

This is the local algebraic step missing from the previous forward
sweeps. It reuses the pinned Mathlib declaration

  IsAffineOpen.arrowStalkMapIso

which explicitly identifies a scheme stalk map between affine opens
with the corresponding Localization.localRingHom.

At an actual closed immersion j : W -> E, where E is affine and
W is affine as a consequence of closedness, we derive:

  ker(O_E,e -> O_W,z)
    = (ker(Γ(E) -> Γ(W))) · O_E,e.

More precisely, the theorem uses the CANONICAL affine-stalk
localization equivalence supplied by the above Mathlib arrow
isomorphism; it is NOT an arbitrarily supplied local-coordinate
or kernel equality. This works without smoothness, regularity,
finite intersection multiplicity or a numeric pairing.

For the genuine finite-place fibre j : E_v -> E of the original
DRR Cartier divisor, the previous forward sweep already proved
the global kernel equality

  ker(Γ(E)->Γ(E_v)) = v · Γ(E).

The final theorem therefore computes the true fibre stalk
kernel from v·Γ(E) under the original affine localization.
This removes one half of the previously conditional hKernel:
the only remaining geometric comparison is identifying the
image of the VERTICAL SURFACE STALK ideal
I_v(x) -> O_E,e with that same localized base-prime ideal.

No arithmetic RR, determinant insertion, Green normalization,
or Weil-to-Cartier equivalence is asserted here.

SOURCE-LEVEL DRAFT: the pinned Lean compiler/kernel audits have
not yet run, and the file is NOT imported in the accepted root.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

/-- A genuine commutative square with isomorphic vertical arrows
transports a ring homomorphism's kernel to the other kernel.

We DO NOT assume an equality of ideals here: it is DERIVED
using injectivity of the target equivalence and surjectivity
of the source equivalence. -/
theorem ringHom_ker_map_of_equiv_square
    {A B C D : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (f : A →+* B) (g : C →+* D)
    (α : A ≃+* C) (β : B ≃+* D)
    (hsq : g.comp α.toRingHom = β.toRingHom.comp f) :
    (RingHom.ker f).map α.toRingHom = RingHom.ker g := by
  have hker : RingHom.ker f =
      (RingHom.ker g).comap α.toRingHom := by
    ext a
    change (f a = 0) ↔ (g (α a) = 0)
    have hw : g (α a) = β (f a) :=
      congrArg (fun k : A →+* D => k a) hsq
    constructor
    · intro ha
      rw [hw, ha, map_zero]
    · intro ha
      apply β.injective
      rw [← hw, ha, map_zero]
  rw [hker, Ideal.map_comap_of_surjective _ α.surjective]

/-- The original finite-fibre immersion has an ACTUAL affine
closed-immersion stalk-kernel formula. It produces, rather than
requires, the localization equivalence from the scheme point.

The conclusion is written in the canonical localization ring to
avoid hiding a change-of-rings behind a synthetic `hKernel`. -/
theorem originalHorizontalVertical_fibreStalkKernel_localizedGlobal
    {K : Type*} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    let j := (originalHorizontalCartierToBase C E).fiberι
      (originalFiniteBasePrime v)
    ∃ (p : PrimeSpectrum Γ(E.D, ⊤))
      (α : E.D.presheaf.stalk (j z) ≃+
        * Localization.AtPrime p.asIdeal),
      (RingHom.ker (j.stalkMap z).hom).map α.toRingHom =
        (RingHom.ker (j.appTop).hom).map
          (algebraMap Γ(E.D, ⊤)
            (Localization.AtPrime p.asIdeal)) := by
  let j := (originalHorizontalCartierToBase C E).fiberι
    (originalFiniteBasePrime v)
  letI : IsClosedImmersion j :=
    originalHorizontalVerticalMeetingToHorizontal_isClosedImmersion C E v
  let W := originalHorizontalVerticalMeetingScheme C E
    (originalFiniteBasePrime v)
  letI : IsAffine W :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine j).1
  have hf : Function.Surjective (j.appTop).hom :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine j).2
  let U : E.D.Opens := ⊤
  let V : W.Opens := ⊤
  let hU : IsAffineOpen U := isAffineOpen_top _
  let hV : IsAffineOpen V := isAffineOpen_top _
  have hVU : V ≤ j ⁻¹ᵁ U := by simp [U, V]
  have hz : z ∈ V := by simp [V]
  let p := hU.primeIdealOf ⟨j z, hVU hz⟩
  let q := hV.primeIdealOf ⟨z, hz⟩
  let f : Γ(E.D, ⊤) →+* Γ(W, ⊤) := (j.appTop).hom
  have hp : q.comap f = p := by
    simpa only [U, V, Scheme.Hom.appLE_top] using
      (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hz)
  let ι := IsAffineOpen.arrowStalkMapIso j U hU V hV hVU hz
  haveI : IsIso ι.hom.left := inferInstance
  haveI : IsIso ι.hom.right := inferInstance
  let α : E.D.presheaf.stalk (j z) ≃+* Localization.AtPrime p.asIdeal :=
    (asIso ι.hom.left).commRingCatIsoToRingEquiv
  let β : W.presheaf.stalk z ≃+* Localization.AtPrime q.asIdeal :=
    (asIso ι.hom.right).commRingCatIsoToRingEquiv
  let g : Localization.AtPrime p.asIdeal →+*
      Localization.AtPrime q.asIdeal :=
    Localization.localRingHom p.asIdeal q.asIdeal f
      (congrArg (fun t : PrimeSpectrum Γ(E.D, ⊤) => t.asIdeal) hp.symm)
  have hw : g.comp α.toRingHom =
      β.toRingHom.comp (j.stalkMap z).hom := by
    simpa only [CommRingCat.hom_comp] using
      congrArg (fun k => k.hom) ι.hom.w
  have hAffine : (RingHom.ker (j.stalkMap z).hom).map α.toRingHom =
      RingHom.ker g :=
    ringHom_ker_map_of_equiv_square
      (j.stalkMap z).hom g α β hw
  have hLoc :
      RingHom.ker g =
        (RingHom.ker f).map
          (algebraMap Γ(E.D, ⊤)
            (Localization.AtPrime p.asIdeal)) := by
    have h := originalSurjectiveAffine_localizedKernel f hf q
    simpa only [hp] using h
  refine ⟨p, α, ?_⟩
  exact hAffine.trans hLoc

/-- On the ACTUAL original horizontal divisor at a nonzero finite
place the localized stalk kernel is the ideal v Γ(E), localized
at the true image point. No global or local fibre-kernel equality
is passed as an input to the theorem. -/
theorem originalHorizontalVertical_fibreStalkKernel_localizedBasePrime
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
      (RingHom.ker (j.stalkMap z).hom).map α.toRingHom =
        (v.asIdeal.map (originalHorizontalGlobalBaseRingHom C E)).map
          (algebraMap Γ(E.D, ⊤)
            (Localization.AtPrime p.asIdeal)) := by
  obtain ⟨p, α, h⟩ :=
    originalHorizontalVertical_fibreStalkKernel_localizedGlobal C E v z
  refine ⟨p, α, ?_⟩
  rw [h, originalHorizontal_verticalGlobalRestrictionKernel C E v]

end ArithCoh.Faltings.Calculus
