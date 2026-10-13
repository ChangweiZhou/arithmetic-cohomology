import RequestProject.Faltings.Calculus.OriginalVerticalFibreSectionKernel
import RequestProject.Faltings.Calculus.ForwardVerticalFibreIdealSupport
import RequestProject.Faltings.Calculus.AffineClosedPullbackKernel
import Mathlib.AlgebraicGeometry.Fiber

/-!
# Faltings §2: the actual horizontal divisor's vertical-fibre kernel
# on EVERY original affine open, not just the whole finite divisor

The old OriginalVerticalFibreSectionKernel result identifies the kernel
on Γ(E.D, ⊤). To reach the genuine H×V stalk intersection number
we need the same equality at arbitrary original affine neighbourhoods
of every e∈E.D. This file constructs it for ALL U∈E.D.affineOpens.

Let e=E.ι≫C.f and e_U=U.ι≫e. The real scheme fibre
  (U.toScheme)×_(Spec O_K)Spec κ(v)
is an ACTUAL pullback of the true finite-place residue-point closed
immersion. Its global sections are the ring pushout; hence the kernel of
Γ(U,O)→Γ(U_v,O) is EXACTLY the extension of the prime-residue kernel
under e_U.appTop. This follows from the previously constructed
ringPushout_kernel_of_surjective, not an assumed affine fibre kernel.

The theorem remains valid at nonreduced closed fibres. It is the
neighbourhood-level input needed to pass to the actual stalk map
E.D.presheaf.stalk e→(E_v).presheaf.stalk z.

No claim that taking stalks commutes with this presentation is made
here: the remaining precise work is that original localization/colimit
comparison, followed by the original surface-stalk ideal image.
Source-level candidate only, no Lean/Lake/CI or kernel audit.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The vertical-fibre closed immersion restricted to EVERY REAL
affine open U of the original arithmetic horizontal Cartier divisor
E.D has exactly the extended residue-field ideal as its kernel.
No synthetic affine algebra B is substituted for Γ(U,O). -/
theorem originalHorizontalVertical_affineOpenFibre_kernel
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (U : E.D.affineOpens) :
    let s : Spec (CommRingCat.of (𝓞 K)) :=
      ⟨v.asIdeal, v.isPrime⟩
    let eU : U.1.toScheme ⟶ Spec (CommRingCat.of (𝓞 K)) :=
      U.1.ι ≫ E.ι ≫ C.f
    RingHom.ker ((eU.fiberι s).appTop.hom) =
      (RingHom.ker
        (((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s).appTop.hom)).map
          eU.appTop.hom := by
  dsimp only
  let s : Spec (CommRingCat.of (𝓞 K)) :=
    ⟨v.asIdeal, v.isPrime⟩
  let eU : U.1.toScheme ⟶ Spec (CommRingCat.of (𝓞 K)) :=
    U.1.ι ≫ E.ι ≫ C.f
  have hs : IsClosed ({s} : Set (Spec (CommRingCat.of (𝓞 K)))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal s).mpr v.isMaximal
  letI : IsClosedImmersion
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s) :=
    isClosed_singleton_iff_isClosedImmersion.mp hs
  letI : IsAffine U.1.toScheme := U.2
  exact affineClosedPullback_appTop_kernel
    (IsPullback.of_hasPullback eU
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s))

/-- The corresponding honest affine fibre-section quotient.
Its target is the ACTUAL original geometric fibre scheme of e_U,
rather than a formal algebraic tensor-product proxy. -/
noncomputable def originalHorizontalVertical_affineOpenFibre_quotEquiv
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (U : E.D.affineOpens) :
    let s : Spec (CommRingCat.of (𝓞 K)) :=
      ⟨v.asIdeal, v.isPrime⟩
    let eU : U.1.toScheme ⟶ Spec (CommRingCat.of (𝓞 K)) :=
      U.1.ι ≫ E.ι ≫ C.f
    (Γ(U.1.toScheme, ⊤) ⧸
      (RingHom.ker
        (((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s).appTop.hom)).map
          eU.appTop.hom) ≃+* Γ(eU.fiber s, ⊤) := by
  dsimp only
  let s : Spec (CommRingCat.of (𝓞 K)) :=
    ⟨v.asIdeal, v.isPrime⟩
  let eU : U.1.toScheme ⟶ Spec (CommRingCat.of (𝓞 K)) :=
    U.1.ι ≫ E.ι ≫ C.f
  letI : IsAffine U.1.toScheme := U.2
  have hs : IsClosed ({s} : Set (Spec (CommRingCat.of (𝓞 K)))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal s).mpr v.isMaximal
  letI : IsClosedImmersion
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s) :=
    isClosed_singleton_iff_isClosedImmersion.mp hs
  letI : IsClosedImmersion (eU.fiberι s) := by
    change IsClosedImmersion
      (pullback.fst eU
        ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s))
    infer_instance
  exact
    (Ideal.quotEquivOfEq
      (originalHorizontalVertical_affineOpenFibre_kernel C E v U).symm).trans
      (RingHom.quotientKerEquivOfSurjective
        ((eU.fiberι s).app_surjective ⊤ (isAffineOpen_top U.1.toScheme)))

end ArithCoh.Faltings.Calculus
