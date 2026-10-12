import RequestProject.Faltings.Calculus.ForwardAmbientVerticalPrimeHorizontal
import RequestProject.Faltings.Calculus.ForwardVerticalStalkKernelFinalCriterion
import RequestProject.Faltings.Calculus.ForwardOriginalFibreResidueFinite
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Ideal.Maps

/-!
# Faltings 1984 §2: close original H×V vertical stalk-kernel gate

Previous, already available source milestones:

1. The original DRR horizontal divisor E is affine and finite-flat
   over O_K; its global fibre-restriction kernel is v Γ(E).
2. The original affine closed immersion W_v -> E has a true
   stalk-kernel description via the PINNED
   IsAffineOpen.arrowStalkMapIso and IsLocalization.ker_map.
3. The ORIGINAL surface vertical fibre X_v -> X kills the prime
   v in every stalk, by the actual pullback square.
4. The two original O_K actions on the horizontal stalk,
   via X and via Γ(E), coincide by germ/stalk naturality.
5. The existing ring-square comparison already gives
   image(I_v(X,x) -> O_E,e) <= ker(O_E,e -> O_W,z).

This file joins (2) and (3)-(4), using the CANONICAL
Gamma(E)-algebra equivalence between O_E,e and its localization.
The equivalence is constructed by pinned Mathlib; its compatibility
with the actual section germ is proved via AlgEquiv.commutes and
not supplied as a new input.

The resulting intended endpoint is the exact ORIGINAL geometric
stalk equality
  ker(O_E,e -> O_W,z) = image(I_v(X,x) -> O_E,e)
and therefore unconditional finite H×V local length (for this
existing relative effective Cartier divisor and a nonzero base prime).

CRITICAL VERIFICATION STATUS:
These are Lean source drafts, not a compiler/kernel proof receipt.
The focused audit must be run under pinned Lean 4.28/Mathlib before
any of these declarations can be counted as established. No source
module is added to the accepted umbrella import here.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- Strengthen the upstream original finite-fibre localized kernel
theorem with the decisive GEMR compatibility of its CANONICAL source
equivalence. We use the actual affine open ⊤ of E.D, not a chosen
algebraic local model. -/
theorem originalHorizontalVertical_fibreKernel_localized_withGerm
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    let j := (originalHorizontalCartierToBase C E).fiberι
      (originalFiniteBasePrime v)
    ∃ (p : PrimeSpectrum Γ(E.D, ⊤))
      (α : E.D.presheaf.stalk (j z) ≃+* Localization.AtPrime p.asIdeal),
      (∀ b : Γ(E.D, ⊤),
        α ((E.D.presheaf.germ ⊤ (j z) trivial).hom b) =
          algebraMap Γ(E.D, ⊤) (Localization.AtPrime p.asIdeal) b) ∧
      (RingHom.ker (j.stalkMap z).hom).map α.toRingHom =
        (v.asIdeal.map (originalHorizontalGlobalBaseRingHom C E)).map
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
    simpa only [U, V] using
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
      congrArg (fun k : _ => k.hom) ι.hom.w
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
  have hGlobal :
      (RingHom.ker (j.stalkMap z).hom).map α.toRingHom =
        (v.asIdeal.map (originalHorizontalGlobalBaseRingHom C E)).map
          (algebraMap Γ(E.D, ⊤)
            (Localization.AtPrime p.asIdeal)) := by
    calc
      _ = RingHom.ker g := hAffine
      _ = (RingHom.ker f).map
          (algebraMap Γ(E.D, ⊤)
            (Localization.AtPrime p.asIdeal)) := hLoc
      _ = (v.asIdeal.map (originalHorizontalGlobalBaseRingHom C E)).map
          (algebraMap Γ(E.D, ⊤)
            (Localization.AtPrime p.asIdeal)) := by
        rw [originalHorizontal_verticalGlobalRestrictionKernel C E v]
  have hGerm :
      ∀ b : Γ(E.D, ⊤),
        α ((E.D.presheaf.germ ⊤ (j z) trivial).hom b) =
          algebraMap Γ(E.D, ⊤) (Localization.AtPrime p.asIdeal) b := by
    letI : Algebra Γ(E.D, ⊤) (E.D.presheaf.stalk (j z)) :=
      E.D.presheaf.algebra_section_stalk ⟨j z, by simp⟩
    letI : IsLocalization.AtPrime
        (E.D.presheaf.stalk (j z)) p.asIdeal :=
      hU.isLocalization_stalk ⟨j z, hVU hz⟩
    intro b
    change
      (IsLocalization.algEquiv p.asIdeal.primeCompl
        (E.D.presheaf.stalk (j z))
        (Localization.AtPrime p.asIdeal))
        (algebraMap Γ(E.D, ⊤) (E.D.presheaf.stalk (j z)) b) =
      algebraMap Γ(E.D, ⊤) (Localization.AtPrime p.asIdeal) b
    exact AlgEquiv.commutes
      (IsLocalization.algEquiv p.asIdeal.primeCompl
        (E.D.presheaf.stalk (j z))
        (Localization.AtPrime p.asIdeal)) b
  exact ⟨p, α, hGerm, hGlobal⟩

/-- Unconditional geometric H×V stalk kernel on the ORIGINAL
projective arithmetic surface, for a genuine DRR relative
effective Cartier horizontal divisor and a nonzero base prime.
No caller supplies hKernel, finite length or a numeric pairing. -/
theorem originalHorizontalVertical_kernelBaseChange_proved
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    originalHorizontalVertical_kernelBaseChangeCondition C E v z := by
  obtain ⟨p, α, hGerm, hGlobal⟩ :=
    originalHorizontalVertical_fibreKernel_localized_withGerm C E v z
  let j := (originalHorizontalCartierToBase C E).fiberι
    (originalFiniteBasePrime v)
  let J : Ideal (E.D.presheaf.stalk (j z)) :=
    (originalHorizontalVertical_localVerticalIdeal C E
      (originalFiniteBasePrime v) z).map
      ((E.ι.stalkMap ((E.ι ≫ C.f).fiberι
        (originalFiniteBasePrime v) z)).hom)
  have hPrime :
      (v.asIdeal.map (originalHorizontalGlobalBaseRingHom C E)).map
        ((E.D.presheaf.germ ⊤ (j z) trivial).hom) ≤ J := by
    simpa only [Ideal.map_map] using
      (originalHorizontalVertical_basePrimeGerm_le_verticalImage C E v z)
  have hAlphaComp :
      α.toRingHom.comp ((E.D.presheaf.germ ⊤ (j z) trivial).hom) =
        algebraMap Γ(E.D, ⊤)
          (Localization.AtPrime p.asIdeal) := by
    ext b
    exact hGerm b
  have hPrimeLocalized :
      (v.asIdeal.map (originalHorizontalGlobalBaseRingHom C E)).map
        (algebraMap Γ(E.D, ⊤)
          (Localization.AtPrime p.asIdeal)) ≤ J.map α.toRingHom := by
    have hMap := Ideal.map_mono (f := α.toRingHom) hPrime
    simpa only [Ideal.map_map, hAlphaComp] using hMap
  have hKerLocalized :
      (RingHom.ker (j.stalkMap z).hom).map α.toRingHom ≤
        J.map α.toRingHom := by
    rw [hGlobal]
    exact hPrimeLocalized
  have hKerLe : RingHom.ker (j.stalkMap z).hom ≤ J := by
    have hBack := Ideal.comap_mono hKerLocalized
    simpa only [Ideal.comap_map_of_bijective _ α.bijective] using hBack
  have hJLe : J ≤ RingHom.ker (j.stalkMap z).hom := by
    exact originalHorizontalVertical_localVerticalImage_le_fibreKernel
      C E (originalFiniteBasePrime v) z
  change RingHom.ker (j.stalkMap z).hom = J
  exact le_antisymm hKerLe hJLe

/-- The actual ORIGINAL local H×V intersection quotient has
finite composition length, derived from genuine fibre Artinianity
and the now source-derived stalk kernel, not as an input. -/
theorem originalHorizontalVertical_localLength_finite_unconditional
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    originalHorizontalVertical_localIntersectionLength C E
      (originalFiniteBasePrime v) z ≠ ⊤ := by
  exact originalHorizontalVertical_localLength_finite_of_fibreKernel
    C E v z (originalHorizontalVertical_kernelBaseChange_proved C E v z)

/-- Original finite H×V arithmetic contribution, with no
additional local base-change, finite-length, zero-dimensionality,
or finite-residue-field hypotheses at the call site. -/
noncomputable def originalHorizontalVertical_finiteContribution_unconditional
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : ℝ :=
  originalHorizontalVertical_finiteContribution_of_onlyFibreKernel
    C E v (fun z =>
      originalHorizontalVertical_kernelBaseChange_proved C E v z)

end ArithCoh.Faltings.Calculus
