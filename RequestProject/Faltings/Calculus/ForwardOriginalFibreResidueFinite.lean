import RequestProject.Faltings.Calculus.ForwardOriginalFibreAffinePresentation
import RequestProject.Faltings.Calculus.ForwardVerticalFibreQuotientDimension
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Artinian.Module

/-!
# Faltings 1984 forward §2: FINITE actual H×V surface-point residue fields

The original horizontal-vs-vertical arithmetic intersection sum
used `log (Nat.card κ(x))` at the ORIGINAL surface point x.
Nat.card of an infinite field is zero, so a finite-residue-field
hypothesis cannot safely be omitted without proof.

The previous round derived the ACTUAL fibre scheme presentation

  W_v := (E.ι ≫ C.f).fiber(v)
       ≅ Spec T_v,
  T_v := Γ(E.D, ⊤) ⊗[O_K] κ(v).

It also DERIVED `Finite T_v` for the original nonzero base
prime v, using the actual DRR finite divisor E and the original
finite residue field O_K/v.

This file now proves the last residue finiteness chain:

  Finite T_v
     → IsArtinianRing T_v
     → Finite (Localization.AtPrime q)
     → Finite O_(Spec T_v,q)
     → Finite O_(W_v,z)
     → Finite κ(W_v,z)
     → Finite κ(X,x_z).

The last implication uses the injectivity of the REAL
`Scheme.Hom.residueFieldMap` for W_v→X. It is valid even
without a closed immersion; maps of fields are injective.

This removes the `hResidueFinite` input of
`originalHorizontalVertical_finiteContribution_of_fibreKernel`:
after composition, the arithmetic H×V local sum remains
conditional ONLY on the exact stalk-kernel base-change
identity `originalHorizontalVertical_kernelBaseChangeCondition`.
Neither numeric intersection lengths nor dimension zero
nor finiteness of residue fields are assumed as inputs.

The remaining hKernel is the genuine affine-localization
compatibility `ker(O_E,e→O_W,z)=I_v O_E,e` along the
original Cartesian square. It must be derived from the
pinned Spec stalk-local-ring description and the already
proved affine tensor-kernel equality; it is NOT asserted
automatically by the scheme iso alone.

Source-only Lean WIP; no successful kernel/typecheck receipt.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The TRUE affine tensor ring of the ORIGINAL horizontal
Cartier divisor after vertical base change is Artinian,
deduced from its proved finite cardinality and the original
scheme-residue field at the finite base prime. -/
theorem originalHorizontal_fibreTensorSpecRing_isArtinian
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)).toAlgebra
    IsArtinianRing
      (Γ(E.D, ⊤) ⊗[𝓞 K]
        (Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  let T := (Spec (CommRingCat.of (𝓞 K))).residueField
    (originalFiniteBasePrime v)
  let F := Γ(E.D, ⊤) ⊗[𝓞 K] T
  letI : Finite F :=
    originalHorizontal_fibreTensorSpecRing_finite C E v
  letI : Algebra T F := Algebra.TensorProduct.rightAlgebra
  letI : Module.Finite T F := Module.Finite.of_finite
  exact IsArtinianRing.of_finite T F

/-- The LOCALIZATION at every true point of the original
horizontal vertical fibre's affine tensor spectrum is a
FINITE SET, since the tensor ring is finite and Artinian. -/
theorem originalHorizontal_fibreTensorSpec_localFinite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    letI : Algebra (𝓞 K)
        ((Spec (CommRingCat.of (𝓞 K))).residueField
          (originalFiniteBasePrime v)) :=
      (originalBaseSchemeResidueRingHom
        (originalFiniteBasePrime v)).toAlgebra
    ∀ q : PrimeSpectrum
        (Γ(E.D, ⊤) ⊗[𝓞 K]
          (Spec (CommRingCat.of (𝓞 K))).residueField
            (originalFiniteBasePrime v)),
      Finite (Localization.AtPrime q.asIdeal) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  let T := Γ(E.D, ⊤) ⊗[𝓞 K]
    (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
  letI : Finite T :=
    originalHorizontal_fibreTensorSpecRing_finite C E v
  letI : IsArtinianRing T :=
    originalHorizontal_fibreTensorSpecRing_isArtinian C E v
  intro q
  exact Finite.of_surjective
    (algebraMap T (Localization.AtPrime q.asIdeal))
    (IsArtinianRing.localization_surjective
      q.asIdeal.primeCompl (Localization.AtPrime q.asIdeal))

/-- The actual original fibre `W_v` has FINITE LOCAL RINGS
at every geometric meeting point. This uses the derived
scheme isomorphism W_v≅Spec(T_v), the ORIGINAL Spec.stalkIso
and the Artinian localization surjection. -/
theorem originalHorizontalVerticalMeeting_stalk_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    Finite
      ((originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v)).presheaf.stalk z) := by
  let vp := originalFiniteBasePrime v
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField vp) :=
    (originalBaseSchemeResidueRingHom vp).toAlgebra
  let T := Γ(E.D, ⊤) ⊗[𝓞 K]
    (Spec (CommRingCat.of (𝓞 K))).residueField vp
  let α := originalHorizontal_fibreTensorSpecIso C E vp
  let q : Spec (CommRingCat.of T) := α.hom z
  letI : Finite (Localization.AtPrime q.asIdeal) :=
    originalHorizontal_fibreTensorSpec_localFinite C E v q
  letI : Finite ((Spec (CommRingCat.of T)).presheaf.stalk q) :=
    Finite.of_surjective
      (Spec.stalkIso (CommRingCat.of T) q).toRingEquiv.toRingHom
      (Spec.stalkIso (CommRingCat.of T) q).surjective
  haveI : IsIso (α.hom.stalkMap z) := inferInstance
  exact Finite.of_surjective
    (α.hom.stalkMap z).hom
    (ConcreteCategory.bijective_of_isIso (α.hom.stalkMap z)).2

/-- The ACTUAL residue field of the horizontal vertical meeting
point is finite, as the quotient of its just-proved finite local ring.
No additional residue-degree or normalization premise. -/
theorem originalHorizontalVerticalMeeting_residueFinite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    Finite
      ((originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v)).residueField z) := by
  letI : Finite
      ((originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v)).presheaf.stalk z) :=
    originalHorizontalVerticalMeeting_stalk_finite C E v z
  exact Finite.of_surjective
    ((originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)).residue z).hom
    Ideal.Quotient.mk_surjective

/-- The ORIGINAL ARITHMETIC SURFACE residue field κ(x_z) is
finite at every true horizontal/vertical intersection point
x_z. It injects into κ(W_v,z) through the original scheme
morphism, so finite κ(W_v,z) suffices; no hResidueFinite
or numeric cardinality equality is passed as an input. -/
theorem originalHorizontalVertical_surfaceResidueFinite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    Finite
      (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z) ⧸
        IsLocalRing.maximalIdeal
          (C.X.presheaf.stalk
            (originalHorizontalVerticalMeetingImmersion C E
              (originalFiniteBasePrime v) z))) := by
  let W := originalHorizontalVerticalMeetingScheme C E
    (originalFiniteBasePrime v)
  let j := originalHorizontalVerticalMeetingImmersion C E
    (originalFiniteBasePrime v)
  letI : Finite (W.residueField z) :=
    originalHorizontalVerticalMeeting_residueFinite C E v z
  exact Finite.of_injective
    (j.residueFieldMap z).hom
    (j.residueFieldMap z).hom.injective

/-- SOURCE-SHAPED H×V finite arithmetic contribution, now
without the old local zero-dimensionality, Artinianity,
or finite residue-field hypotheses.

The SINGLE predecessor `hKernel` is the precise stalk
base-change identity between the actual vertical ideal in
O_E,e and the kernel of E_v→E. It remains honest
scheme-local geometry, NOT the final intersection number.
All finite-length and finite-cardinality prerequisites
are produced in the preceding theorems. -/
noncomputable def originalHorizontalVertical_finiteContribution_of_onlyFibreKernel
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hKernel : ∀ z : originalHorizontalVerticalMeetingScheme C E
        (originalFiniteBasePrime v),
      originalHorizontalVertical_kernelBaseChangeCondition C E v z) : ℝ :=
  originalHorizontalVertical_finiteContribution_of_fibreKernel
    C E v hKernel
    (fun z => originalHorizontalVertical_surfaceResidueFinite C E v z)

end ArithCoh.Faltings.Calculus
