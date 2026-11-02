module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentIdealSheafDonor
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Spread the genuine vertical component's native ideal-stalk basis

This is the next reverse gap-5 Cartier producer.  The original immersion
ideal is a finitely presented module on each affine neighborhood, and its
actual localization at a component point is a rank-one free module.

Mathlib's *basis-preserving* finite-presentation localization theorem
lifts this specific native singleton basis to a principal affine
localization, without postulating local Cartier equations, frames, or
a horizontal finite-flat divisor.  The produced denominator avoids the
original point prime, so its genuine scheme basic open contains the point.

Converting this basis of localized genuine ideal-module sections to a
regular equation and a frame of the actual ideal sheaf on every subopen
is the remaining step toward globally invertible ideal sheaf.

Verification status is recorded in the accompanying focused receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open Module
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The existing actual component-stalk singleton basis spreads, by
finite presentation, to a basis of the SAME original immersion ideal
section module on a principal localization of an affine neighborhood.

The denominator is in the complement of the actual affine point prime.
This is strictly stronger than a basis at that stalk, but does not
silently identify localized sections with global sheaf frames. -/
theorem originalRegularModel_componentIdeal_existsPrincipalLocalizedBasis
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
    ∃ (r : Γ(C.X,U)),
      r ∈ (hU.primeIdealOf ⟨i z,hz⟩).asIdeal.primeCompl ∧
      Nonempty (Basis Unit (Localization (.powers r))
        (LocalizedModule (.powers r) Γ(immersionIdealSheaf i,U))) := by
  let i := originalVerticalComponentImmersion C x v hx
  letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C x v hx
  letI := C.X.presheaf.algebra_section_stalk ⟨i z,hz⟩
  letI := hU.isLocalization_stalk ⟨i z,hz⟩
  let S := (hU.primeIdealOf ⟨i z,hz⟩).asIdeal.primeCompl
  let f := immersionIdealSectionsToNativeStalkKernel i U hU z hz
  letI : IsLocalizedModule S f :=
    immersionIdealSectionsToNativeStalkKernel_isLocalizedModule i U hU z hz
  letI : Module.FinitePresentation Γ(C.X,U) Γ(immersionIdealSheaf i,U) :=
    originalVerticalComponent_idealSheaf_affineFinitePresentation C x v hx U hU
  obtain ⟨b⟩ :=
    originalRegularModel_componentStalk_singletonBasis C hregular hdim x v hx z
  obtain ⟨r, hr, b', _⟩ :=
    Module.FinitePresentation.exists_basis_localizedModule_powers
      S f (C.X.presheaf.stalk (i z)) b
  exact ⟨r, hr, ⟨b'⟩⟩

/-- Unlike the abstract assertion that freeness holds on some set,
the neighborhood below is an ACTUAL principal open of the original
arithmetic surface, containing the image of the original component
point. The basis belongs to its original affine ideal-module. -/
theorem originalRegularModel_componentIdeal_existsBasicOpenBasis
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
    ∃ (r : Γ(C.X,U)),
      i z ∈ C.X.basicOpen r ∧
      Nonempty (Basis Unit (Localization (.powers r))
        (LocalizedModule (.powers r) Γ(immersionIdealSheaf i,U))) := by
  let i := originalVerticalComponentImmersion C x v hx
  obtain ⟨r, hr, hb⟩ :=
    originalRegularModel_componentIdeal_existsPrincipalLocalizedBasis
      C hregular hdim x v hx U hU z hz
  have hp : hU.primeIdealOf ⟨i z,hz⟩ ∈ PrimeSpectrum.basicOpen r :=
    (PrimeSpectrum.mem_basicOpen r _).mpr hr
  have hy : i z ∈ C.X.basicOpen r := by
    have h := hp
    rw [← hU.fromSpec_preimage_basicOpen r] at h
    change hU.fromSpec (hU.primeIdealOf ⟨i z,hz⟩) ∈ C.X.basicOpen r at h
    simpa only [hU.fromSpec_primeIdealOf] using h
  exact ⟨r, hy, hb⟩


/-- The stronger *matched* version: for any specified basis of the
ORIGINAL stalk kernel, the produced principal-localized basis has
literally that basis as its image under the existing localized germ
map. In particular, this is not merely an unrelated projective
rank-one module in an auxiliary localization. -/
theorem originalRegularModel_componentIdeal_existsMatchedPrincipalBasis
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
    (hz : originalVerticalComponentImmersion C x v hx z ∈ U)
    (b : Basis Unit
      (C.X.presheaf.stalk (originalVerticalComponentImmersion C x v hx z))
      (RingHom.ker ((originalVerticalComponentImmersion C x v hx).stalkMap z).hom)) :
    let i := originalVerticalComponentImmersion C x v hx
    letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C x v hx
    letI := C.X.presheaf.algebra_section_stalk ⟨i z,hz⟩
    letI := hU.isLocalization_stalk ⟨i z,hz⟩
    let f := immersionIdealSectionsToNativeStalkKernel i U hU z hz
    letI : IsLocalizedModule (hU.primeIdealOf ⟨i z,hz⟩).asIdeal.primeCompl f :=
      immersionIdealSectionsToNativeStalkKernel_isLocalizedModule i U hU z hz
    ∃ (r : Γ(C.X,U))
      (hr : r ∈ (hU.primeIdealOf ⟨i z,hz⟩).asIdeal.primeCompl)
      (b' : Basis Unit (Localization (.powers r))
        (LocalizedModule (.powers r) Γ(immersionIdealSheaf i,U))),
      ∀ j, (LocalizedModule.lift (.powers r) f
        (fun s => IsLocalizedModule.map_units f
          ⟨s.1, SetLike.le_def.mp (Submonoid.powers_le.mpr hr) s.2⟩))
          (b' j) = b j := by
  let i := originalVerticalComponentImmersion C x v hx
  letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C x v hx
  letI := C.X.presheaf.algebra_section_stalk ⟨i z,hz⟩
  letI := hU.isLocalization_stalk ⟨i z,hz⟩
  let S := (hU.primeIdealOf ⟨i z,hz⟩).asIdeal.primeCompl
  let f := immersionIdealSectionsToNativeStalkKernel i U hU z hz
  letI : IsLocalizedModule S f :=
    immersionIdealSectionsToNativeStalkKernel_isLocalizedModule i U hU z hz
  letI : Module.FinitePresentation Γ(C.X,U) Γ(immersionIdealSheaf i,U) :=
    originalVerticalComponent_idealSheaf_affineFinitePresentation C x v hx U hU
  exact Module.FinitePresentation.exists_basis_localizedModule_powers
    S f (C.X.presheaf.stalk (i z)) b

end ArithCoh.Faltings.Calculus
