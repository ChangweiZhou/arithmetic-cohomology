module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalRegularModelComponentGenerator
public import RequestProject.Faltings.Calculus.ImmersionIdealStalkLocalization
public import Mathlib.RingTheory.Ideal.Basis

/-!
# The native original vertical-component ideal has rank one at its points

We retain the SAME actual closed immersion and stalk-map kernel.  The
regular-local generator and the original ideal-module localization were
proved upstream.  This module reuses Mathlib's basis of a nonzero
principal ideal; it does not create a model divisor or postulate a
Cartier frame.

The open-neighborhood spreading, complement-of-support unit frames,
and the global LocallyRankOne conclusion are separate obligations.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open Module
open ArithCoh.Curves

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- A singleton basis for the SAME native ideal of the original
vertical-component immersion at every actual component point.  It is
constructed, rather than supplied as a local Cartier-frame hypothesis. -/
theorem originalRegularModel_componentStalk_singletonBasis
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (z : originalVerticalComponentScheme C x v hx) :
    Nonempty (Basis Unit
      (C.X.presheaf.stalk (originalVerticalComponentImmersion C x v hx z))
      (RingHom.ker ((originalVerticalComponentImmersion C x v hx).stalkMap z).hom)) := by
  classical
  obtain ⟨t, ht, ht0, _⟩ :=
    originalRegularModel_componentStalk_regularGenerator C hregular hdim x v hx z
  rw [ht]
  exact ⟨Ideal.basisSpanSingleton (Basis.singleton Unit _) ht0⟩

/-- In particular the original component's native immersion ideal stalk
is a free rank-one module at every point of the component. -/
theorem originalRegularModel_componentStalk_free
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (z : originalVerticalComponentScheme C x v hx) :
    Module.Free
      (C.X.presheaf.stalk (originalVerticalComponentImmersion C x v hx z))
      (RingHom.ker ((originalVerticalComponentImmersion C x v hx).stalkMap z).hom) := by
  obtain ⟨b⟩ :=
    originalRegularModel_componentStalk_singletonBasis C hregular hdim x v hx z
  exact Module.Free.of_basis b

/-- The SAME singleton basis can be transported backwards along the
existing isomorphism from the localized genuine affine ideal-module to
the native component stalk kernel.  No second ideal is introduced. -/
theorem originalRegularModel_componentAffineIdeal_localizedBasis
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (U : C.X.Opens) (hU : IsAffineOpen U)
    (z : originalVerticalComponentScheme C x v hx)
    (hz : originalVerticalComponentImmersion C x v hx z ∈ U) :
    let i := originalVerticalComponentImmersion C x v hx
    letI := C.X.presheaf.algebra_section_stalk ⟨i z, hz⟩
    letI := hU.isLocalization_stalk ⟨i z, hz⟩
    Nonempty (Basis Unit (C.X.presheaf.stalk (i z))
      ((RingHom.ker (i.app U).hom).localized'
        (C.X.presheaf.stalk (i z))
        (hU.primeIdealOf ⟨i z, hz⟩).asIdeal.primeCompl
        (Algebra.linearMap Γ(C.X, U) (C.X.presheaf.stalk (i z))))) := by
  let i := originalVerticalComponentImmersion C x v hx
  letI := originalVerticalComponent_isClosedImmersion C x v hx
  letI := C.X.presheaf.algebra_section_stalk ⟨i z, hz⟩
  letI := hU.isLocalization_stalk ⟨i z, hz⟩
  obtain ⟨b⟩ :=
    originalRegularModel_componentStalk_singletonBasis C hregular hdim x v hx z
  exact ⟨b.map (affineIdealLocalizedEquiv i U hU z hz).symm⟩

end ArithCoh.Faltings.Calculus
