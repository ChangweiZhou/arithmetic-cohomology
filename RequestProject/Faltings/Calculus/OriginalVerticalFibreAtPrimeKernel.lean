import RequestProject.Faltings.Calculus.OriginalVerticalFibreLocalizedKernel
import RequestProject.Faltings.Calculus.OriginalVerticalFibreSectionKernel
import RequestProject.Faltings.Calculus.ForwardVerticalFibreIdealSupport
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RingHom.Surjective

/-!
# Faltings §2: actual prime-local vertical fibre kernel

For the original finite flat horizontal Cartier E over O_K and a true
nonzero base prime v, let j:E_v→E be the original geometric fibre.
Both schemes are affine because E is finite over the affine base, and
j is a closed immersion. Consequently its ORIGINAL section-ring map
g:Γ(E,O)→Γ(E_v,O) is surjective.

For an ACTUAL prime z of Γ(E_v,O) and its contracted original
prime p=g⁻¹z, the canonical local-ring hom Γ(E,O)_p→Γ(E_v,O)_z
is itself surjective. More importantly its kernel is the localization
of the actual base-prime vertical ideal from the true original scheme.

This applies the pinned IsLocalization.ker_map to exactly the
prime-complement submonoids, using the pinned
Submonoid.map_comap_eq_of_surjective. Unlike earlier iteration 89,
the target is now the genuine prime-local ring rather than a
localization at an unspecified image submonoid.

Remaining: transport via Spec.stalkIso to the native scheme stalks
and compare the surface vertical ideal under E.ι; only then apply
the already established Artinian finite-length producer. These
remain separate mathematical obligations.

Uncompiled U source, not a kernel acceptance receipt.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Surjectivity of the actual original affine horizontal-fibre
section map follows from the true closed immersion j:E_v→E. -/
theorem originalVerticalFibreSection_surjective
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Function.Surjective
      (((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v)).appTop.hom) := by
  let s := originalFiniteBasePrime v
  letI : IsClosedImmersion
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s) :=
    originalFiniteBasePrime_isClosedImmersion v
  letI : IsClosedImmersion ((E.ι ≫ C.f).fiberι s) := by
    change IsClosedImmersion (pullback.fst (E.ι ≫ C.f)
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s))
    infer_instance
  exact ((E.ι ≫ C.f).fiberι s).app_surjective ⊤
    (isAffineOpen_top E.D)

/-- The local-ring hom induced by the TRUE geometric E_v→E
on any actual fibre prime z is a surjective ring map. -/
theorem originalVerticalFibreSection_localRingHom_surjective
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : PrimeSpectrum
      (Γ((E.ι ≫ C.f).fiber (originalFiniteBasePrime v), ⊤))) :
    let g := (((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v)).appTop.hom)
    Function.Surjective
      (Localization.localRingHom (z.asIdeal.comap g) z.asIdeal g rfl) := by
  dsimp only
  let g := ((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v)).appTop.hom
  exact RingHom.surjective_localRingHom_of_surjective
    g (originalVerticalFibreSection_surjective C E v) z.asIdeal

/-- Exact kernel on the ORIGINAL prime-local section rings,
expressed as the extension of the actual v-fibre ideal of E.
No extra stalk-kernel condition or local length is assumed. -/
theorem originalVerticalFibreSection_localRingHom_kernel
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : PrimeSpectrum
      (Γ((E.ι ≫ C.f).fiber (originalFiniteBasePrime v), ⊤))) :
    let B := Γ(E.D, ⊤)
    let F := Γ((E.ι ≫ C.f).fiber (originalFiniteBasePrime v), ⊤)
    let g : B →+* F :=
      (((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v)).appTop.hom)
    let p : Ideal B := z.asIdeal.comap g
    RingHom.ker (Localization.localRingHom p z.asIdeal g rfl) =
      ((RingHom.ker
        (((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
          (originalFiniteBasePrime v)).appTop.hom)).map
        (E.ι ≫ C.f).appTop.hom).map
          (algebraMap B (Localization.AtPrime p)) := by
  dsimp only
  let B := Γ(E.D, ⊤)
  let F := Γ((E.ι ≫ C.f).fiber (originalFiniteBasePrime v), ⊤)
  let g : B →+* F :=
    (((E.ι ≫ C.f).fiberι (originalFiniteBasePrime v)).appTop.hom)
  let p : Ideal B := z.asIdeal.comap g
  have hSurj : Function.Surjective g :=
    originalVerticalFibreSection_surjective C E v
  have hMap :
      Submonoid.map g p.primeCompl = z.asIdeal.primeCompl := by
    exact Submonoid.map_comap_eq_of_surjective hSurj z.asIdeal.primeCompl
  have hKer :
      RingHom.ker (Localization.localRingHom p z.asIdeal g rfl) =
        (RingHom.ker g).map (algebraMap B (Localization.AtPrime p)) := by
    simpa only [Localization.localRingHom] using
      (IsLocalization.ker_map
        (S := Localization.AtPrime p)
        (Q := Localization.AtPrime z.asIdeal) g hMap)
  rw [hKer]
  exact congrArg (Ideal.map (algebraMap B (Localization.AtPrime p)))
    (originalVerticalFibreSection_kernel C.f E v)

end ArithCoh.Faltings.Calculus
