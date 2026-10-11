import RequestProject.Faltings.Calculus.ForwardOriginalLengthQuotientTransport
import RequestProject.Faltings.Calculus.ForwardVerticalFibreStalkArtinian
import RequestProject.Faltings.Calculus.ForwardOriginalFibreAffinePresentation
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Spec

/-!
# Faltings 1984 §2: original SURFACE intersection quotient = true affine fibre local ring

Existing original source geometry (reused, not re-proved):
- C.X is the true projective flat arithmetic surface;
- E.ι:E.D -> C.X is the DRR effective relative Cartier divisor;
- W_v := (E.ι ≫ C.f).fiber(v) is its TRUE vertical meeting scheme;
- the canonical source affine model is
    alpha : W_v ≅ Spec(T_v),
    T_v := Γ(E.D,⊤) ⊗[O_K] κ(v);
- conditional on the single original geometric vertical kernel
  base-change comparison `hKernel`, the existing theorem constructs
    O_(X,x)/(I_H+I_v) ≃+* O_(W_v,z).

Here we finish the *next* entirely geometric identification:
take the stalk map of the ORIGINAL scheme isomorphism alpha, and
then the PINNED Mathlib Spec.stalkIso. Their composition constructs
    O_(X,x)/(I_H+I_v) ≃+* (T_v)_q,
where q = alpha(z) is the TRUE corresponding prime, with no
arbitrary choice of ring/point/stalk-equivalence certificate.

The preceding module proves that this RING EQUIVALENCE is enough
to transport the honest ORIGINAL SURFACE module length:
    length_(O_X,x)(O_X,x/(I_H+I_v))
       = length_((T_v)_q)((T_v)_q).

No residue-degree-one assumption, nilpotent truncation, synthetic
intersection multiplicity or arithmetic RR equality enters here.

The result remains CONDITIONAL ONLY on the earlier precise
source-geometry `hKernel`; its candidate discharge lives on the
separate ambient-stalk branch and has NOT been kernel certified.
All these new Lean declarations also require pinned elaboration.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- Geometric ring equivalence from the ORIGINAL two-ideal
SURFACE quotient to the localization of the ORIGINAL finite
fibre's actual affine coordinate algebra at the true point q.
No arbitrary affine-algebra or localization map is supplied. -/
noncomputable def originalHorizontalVertical_surfaceQuotientEquivFibreTensorLocal
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v))
    (hKernel : originalHorizontalVertical_kernelBaseChangeCondition C E v z) :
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
    let q : PrimeSpectrum T :=
      (originalHorizontal_fibreTensorSpecIso C E
        (originalFiniteBasePrime v)).hom z
    (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z) ⧸
      (originalHorizontalVertical_localHorizontalIdeal C E
          (originalFiniteBasePrime v) z ⊔
        originalHorizontalVertical_localVerticalIdeal C E
          (originalFiniteBasePrime v) z))
      ≃+* Localization.AtPrime q.asIdeal := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  let vp := originalFiniteBasePrime v
  let T := Γ(E.D, ⊤) ⊗[𝓞 K]
    (Spec (CommRingCat.of (𝓞 K))).residueField vp
  let W := originalHorizontalVerticalMeetingScheme C E vp
  let α := originalHorizontal_fibreTensorSpecIso C E vp
  let q : Spec (CommRingCat.of T) := α.hom z
  haveI : IsIso (α.hom.stalkMap z) := inferInstance
  let eW : W.presheaf.stalk z ≃+*
      (Spec (CommRingCat.of T)).presheaf.stalk q :=
    (asIso (α.hom.stalkMap z)).commRingCatIsoToRingEquiv.symm
  let eSpec : (Spec (CommRingCat.of T)).presheaf.stalk q ≃+*
      Localization.AtPrime q.asIdeal :=
    (Spec.stalkIso (CommRingCat.of T) q).commRingCatIsoToRingEquiv
  exact (originalHorizontalVertical_surfaceQuotientEquivFibreStalk
    C E v z hKernel).trans (eW.trans eSpec)

/-- The ORIGINAL source §2 local intersection MULTIPLICITY,
defined using the two genuine vertical and horizontal ideals
in O_(X,x), is EXACTLY the self-module composition length
of the actual finite-fibre tensor LOCAL RING.

This is no longer an assumed numerical equality between an
arbitrary local intersection and a convenient Artinian algebra.
Only the separate scheme-theoretic `hKernel` comparison remains
as an explicit geometric predecessor. -/
theorem originalHorizontalVertical_localLength_eq_fibreTensorLocalLength
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v))
    (hKernel : originalHorizontalVertical_kernelBaseChangeCondition C E v z) :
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
    let q : PrimeSpectrum T :=
      (originalHorizontal_fibreTensorSpecIso C E
        (originalFiniteBasePrime v)).hom z
    originalHorizontalVertical_localIntersectionLength C E
      (originalFiniteBasePrime v) z =
      Module.length (Localization.AtPrime q.asIdeal)
        (Localization.AtPrime q.asIdeal) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Algebra (𝓞 K)
      ((Spec (CommRingCat.of (𝓞 K))).residueField
        (originalFiniteBasePrime v)) :=
    (originalBaseSchemeResidueRingHom
      (originalFiniteBasePrime v)).toAlgebra
  let x := originalHorizontalVerticalMeetingImmersion C E
    (originalFiniteBasePrime v) z
  let J : Ideal (C.X.presheaf.stalk x) :=
    originalHorizontalVertical_localHorizontalIdeal C E
        (originalFiniteBasePrime v) z ⊔
      originalHorizontalVertical_localVerticalIdeal C E
        (originalFiniteBasePrime v) z
  change Module.length (C.X.presheaf.stalk x)
    (C.X.presheaf.stalk x ⧸ J) = _
  exact originalLength_quotient_eq_ringEquivSelf J
    (originalHorizontalVertical_surfaceQuotientEquivFibreTensorLocal
      C E v z hKernel)

end ArithCoh.Faltings.Calculus
