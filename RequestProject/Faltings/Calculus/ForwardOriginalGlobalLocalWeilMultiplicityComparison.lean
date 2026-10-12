import RequestProject.Faltings.Calculus.ForwardOriginalUFDLocalDVRFactorCount
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalDVRLocalizationOrder
import RequestProject.Faltings.Calculus.ForwardOriginalGlobalWeilPointBridge
import RequestProject.Faltings.Calculus.ForwardOriginalMeetingBaseUniformizer

/-!
# Faltings 1984 §2 — exact LAST geometric gate for local/global Weil multiplicity

Three separate source-grounded results now exist:

1. Mathlib's true fromSpecStalk x is a flat preimmersion:
     O_(X,y) ≃+* (O_(X,x))_P,
   for y=fromSpecStalk_x(P), and ht(P)=1 gives a
   GLOBAL section1HeightOnePoint of the ORIGINAL X.

2. IsDiscreteValuationRing.addVal is invariant under this
   genuine ring equivalence; it computes the global
   Weil coefficient in the true local localization.

3. For A=O_(X,x) a UFD, if the height-one local prime
   P=(t), its DVR localization gives
     ord_(A_P)(image(π)) = count_{Associated t}(f)
   for any real UFD factorization π=(product f)*unit.

The ONLY missing equality identifying these three
theorems is the *SCALAR NATURALITY* of the genuine
scheme-stalk localization map at the original base
uniformizer r_v:

   α((C.f.stalkMap y)(r_v))
     = (algebraMap O_(X,x) (O_(X,x))_P)
         ((C.f.stalkMap x)(r_v)).

This file packages that singular mathematical dependency
and derives the EXACT equality of the actual
global geometric Weil coefficient and local UFD
factor multiplicity. It does NOT pass numerical
intersection values, arbitrary degree functions or a
new artificial component model as hypotheses.

The naturality equality is geometric and must still be
discharged from the pinned stalkSpecializes_stalkMap
and StructureSheaf.toStalk_stalkSpecializes
squares. Therefore this is a CONDITIONAL source
candidate, not the unconditional global Weil-Cartier
identification and not a Faltings RR/Noether proof.

User-directed source-only development: no compilation.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- Local UFD associate-class multiplicity is EXACTLY the
intrinsic original GLOBAL vertical Weil coefficient at y,
provided the single canonical scheme-stalk BASE SCALAR
naturality square is compatible with the constructed
localization equivalence.

All other normalizations, including the chosen base
uniformizer, are fixed by the ORIGINAL geometry.
No global pairing or intersection-number identity is
assumed. -/
theorem originalVerticalWeil_globalOrder_eq_UFDfactorCount_of_stalkNaturality
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x : C.X)
    (hx : C.f x = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk x)]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk x)]
    (t : C.X.presheaf.stalk x) (ht : Irreducible t)
    (hy :
      C.f (originalSurface_irreducibleFactorGlobalPoint
        C x t ht) = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk
      (originalSurface_irreducibleFactorGlobalPoint C x t ht))]
    [IsDiscreteValuationRing (C.X.presheaf.stalk
      (originalSurface_irreducibleFactorGlobalPoint C x t ht))]
    (f : Multiset (C.X.presheaf.stalk x))
    (hf : ∀ s ∈ f, Irreducible s)
    (u : (C.X.presheaf.stalk x)ˣ)
    (hπ :
      (C.f.stalkMap x).hom
        (hx.symm ▸ originalFinitePrime_baseStalkUniformizer v) =
        f.prod * (u : C.X.presheaf.stalk x))
    (hScalarNaturality :
      let P : PrimeSpectrum (C.X.presheaf.stalk x) :=
        ⟨Ideal.span {t},
          (Ideal.span_singleton_prime
            (I := (⊥ : Ideal (C.X.presheaf.stalk x))) ht.ne_zero).mpr
            (UniqueFactorizationMonoid.irreducible_iff_prime.mp ht)⟩
      let y := surfaceStalkPrime_globalPoint C.X x P
      let alpha :=
        originalSurface_stalkAtGlobalPrimeEquivLocalization C.X x P
      alpha
        ((C.f.stalkMap y).hom
          (hy.symm ▸ originalFinitePrime_baseStalkUniformizer v)) =
        algebraMap (C.X.presheaf.stalk x)
          (Localization.AtPrime P.asIdeal)
          ((C.f.stalkMap x).hom
            (hx.symm ▸ originalFinitePrime_baseStalkUniformizer v))) :
    originalVerticalWeil_globalOrder C v
        (originalSurface_irreducibleFactorGlobalPoint C x t ht) hy =
      (f.countP (fun s => Associated s t) : ℕ∞) := by
  let P : PrimeSpectrum (C.X.presheaf.stalk x) :=
    ⟨Ideal.span {t},
      (Ideal.span_singleton_prime
        (I := (⊥ : Ideal (C.X.presheaf.stalk x))) ht.ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp ht)⟩
  let y := originalSurface_irreducibleFactorGlobalPoint C x t ht
  let alpha :=
    originalSurface_stalkAtGlobalPrimeEquivLocalization C.X x P
  letI : IsDiscreteValuationRing (Localization.AtPrime P.asIdeal) :=
    alpha.isDiscreteValuationRing
  let π : C.X.presheaf.stalk x :=
    (C.f.stalkMap x).hom
      (hx.symm ▸ originalFinitePrime_baseStalkUniformizer v)
  have hGeom :=
    originalVerticalWeil_globalOrder_eq_stalkLocalizationOrder
      C v x P hy
  have hLocal :
      IsDiscreteValuationRing.addVal (Localization.AtPrime P.asIdeal)
        (algebraMap (C.X.presheaf.stalk x)
          (Localization.AtPrime P.asIdeal) π) =
        (f.countP (fun s => Associated s t) : ℕ∞) :=
    originalUFD_factorCount_eq_localizationDvrOrder
      t π ht f hf u hπ
  calc
    originalVerticalWeil_globalOrder C v y hy =
        IsDiscreteValuationRing.addVal
          (Localization.AtPrime P.asIdeal)
          (alpha ((C.f.stalkMap y).hom
            (hy.symm ▸ originalFinitePrime_baseStalkUniformizer v))) := hGeom
    _ = IsDiscreteValuationRing.addVal
          (Localization.AtPrime P.asIdeal)
          (algebraMap (C.X.presheaf.stalk x)
            (Localization.AtPrime P.asIdeal) π) := by
      rw [hScalarNaturality]
    _ = (f.countP (fun s => Associated s t) : ℕ∞) := hLocal

/-- In particular, the GLOBAL intrinsic natural-number Weil
multiplicity agrees with the UFD factor count, since the
true arithmetic surface is flat and the original DVR
order is already known finite.

The only geometric compatibility still awaiting a
standalone source proof is hScalarNaturality above. -/
theorem originalVerticalWeil_globalMultiplicity_eq_UFDfactorCount_of_stalkNaturality
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x : C.X)
    (hx : C.f x = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk x)]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk x)]
    (t : C.X.presheaf.stalk x) (ht : Irreducible t)
    (hy :
      C.f (originalSurface_irreducibleFactorGlobalPoint
        C x t ht) = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk
      (originalSurface_irreducibleFactorGlobalPoint C x t ht))]
    [IsDiscreteValuationRing (C.X.presheaf.stalk
      (originalSurface_irreducibleFactorGlobalPoint C x t ht))]
    (f : Multiset (C.X.presheaf.stalk x))
    (hf : ∀ s ∈ f, Irreducible s)
    (u : (C.X.presheaf.stalk x)ˣ)
    (hπ :
      (C.f.stalkMap x).hom
        (hx.symm ▸ originalFinitePrime_baseStalkUniformizer v) =
        f.prod * (u : C.X.presheaf.stalk x))
    (hScalarNaturality :
      let P : PrimeSpectrum (C.X.presheaf.stalk x) :=
        ⟨Ideal.span {t},
          (Ideal.span_singleton_prime
            (I := (⊥ : Ideal (C.X.presheaf.stalk x))) ht.ne_zero).mpr
            (UniqueFactorizationMonoid.irreducible_iff_prime.mp ht)⟩
      let y := surfaceStalkPrime_globalPoint C.X x P
      let alpha :=
        originalSurface_stalkAtGlobalPrimeEquivLocalization C.X x P
      alpha ((C.f.stalkMap y).hom
        (hy.symm ▸ originalFinitePrime_baseStalkUniformizer v)) =
        algebraMap (C.X.presheaf.stalk x)
          (Localization.AtPrime P.asIdeal)
          ((C.f.stalkMap x).hom
            (hx.symm ▸ originalFinitePrime_baseStalkUniformizer v))) :
    originalVerticalWeil_globalMultiplicity C v
        (originalSurface_irreducibleFactorGlobalPoint C x t ht) hy =
      f.countP (fun s => Associated s t) := by
  have h :=
    originalVerticalWeil_globalOrder_eq_UFDfactorCount_of_stalkNaturality
      C v x hx t ht hy f hf u hπ hScalarNaturality
  rw [originalVerticalWeil_globalMultiplicity_correct] at h
  exact_mod_cast h

end ArithCoh.Faltings.Calculus
