import RequestProject.Faltings.Calculus.ForwardOriginalGlobalLocalWeilMultiplicityComparison
import RequestProject.Faltings.Calculus.ForwardOriginalStalkPrimeLocalizationNaturality
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalStalkSpecialization
import RequestProject.Faltings.Calculus.ForwardOriginalMeetingBaseUniformizer
import RequestProject.Faltings.Calculus.ForwardOriginalGlobalWeilPointBridge
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Faltings 1984 §2 — global Weil order = canonical local factor multiplicity

The previous sweep's precise remaining hScalarNaturality is now
provided by the candidate proof
  originalSurface_stalkLocalization_stalkSpecializes,
from the actual pinned stalk maps and Spec structure sheaf.

Combined with the real arithmetic base scalar's
  originalSurface_verticalUniformizer_specializes,
this identifies the valuation's argument at the TRUE
global vertical point with the localization of the
actual original surface base-uniformizer equation.

This file then PRODUCES the UFD factor multiset of that
equation, using the pinned canonical
  UniqueFactorizationMonoid.factors
(and factors_prod), instead of accepting a chosen
factorization or a synthetic divisor table.

For any true factor t in this canonical multiset, the
global scheme point
   y := X.fromSpecStalk_x((t))
is shown to lie above the nonzero prime v; it is a genuine
global codimension-one point by the ring-level
stalk localization theorem of this sweep. Its intrinsic
Weil coefficient is the actual DVR order of the
original base uniformizer at O_X,y.

The resulting mathematical identity is

  m_y(X_v)
    = count_{s in factors(pi_x)} [Associated s t],

with repetitions and nilpotent special-fibre thickness
retained. There is NO new hScalar, chosen factorization,
hRegularπ, hLength, assumed pairing or fake Weil
coefficient among the hypotheses.

ONLY actual arithmetic MODEL-GEOMETRY hypotheses remain:
- the original surface local ring O_X,x is an integral UFD;
- the original global codimension-one ring O_X,y is a DVR.
They are NOT asserted for every projective-flat model.

If verified, this is the precise local-to-global
Weil-multiplicity gluing ingredient, independent of
which crossing point x was used to identify y.

LEAN SOURCE DRAFT: no compilation or kernel audit was
run, and this source must not be merged as a certified
theorem before the new localization/naturality chain
passes focused verification.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- The canonical nonzero vertical parameter in the TRUE
original arithmetic surface stalk at x, derived from
the chosen uniformizer of the actual base prime v. -/
noncomputable def originalSurface_canonicalVerticalEquationAt
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x : C.X) (hx : C.f x = originalFiniteBasePrime v) :
    C.X.presheaf.stalk x :=
  (C.f.stalkMap x).hom
    (hx.symm ▸ originalFinitePrime_baseStalkUniformizer v)

/-- The canonical original surface vertical equation is
NONZERO, deduced from the true `C.flat` morphism and
the number-field base DVR. -/
theorem originalSurface_canonicalVerticalEquationAt_ne_zero
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x : C.X) (hx : C.f x = originalFiniteBasePrime v) :
    originalSurface_canonicalVerticalEquationAt C v x hx ≠ 0 := by
  let r : (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk (C.f x) :=
    hx.symm ▸ originalFinitePrime_baseStalkUniformizer v
  have hr : IsRegular r := by
    simpa only [hx] using
      originalFinitePrime_baseStalkUniformizer_regular v
  exact originalSurface_verticalBaseStalkScalar_ne_zero C x r hr

/-- The original GLOBAL vertical Weil coefficient, attached to
the TRUE codimension-one surface point y represented by a
canonical UFD factor t, equals its ACTUAL UFD multiplicity.

The factor multiset is constructed canonically from the
ORIGINAL base equation in O_X,x. The sole global
scheme-theoretic hypotheses are real integral/UFD
geometry at x and DVR geometry at y. No hScalarNaturality
or chosen-factorization input remains. -/
theorem originalVerticalWeil_globalOrder_eq_canonicalFactorMultiplicity
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x : C.X)
    (hx : C.f x = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk x)]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk x)]
    (t : C.X.presheaf.stalk x)
    (ht : Irreducible t)
    (htFactor : t ∈ UniqueFactorizationMonoid.factors
      (originalSurface_canonicalVerticalEquationAt C v x hx))
    [IsDomain (C.X.presheaf.stalk
      (originalSurface_irreducibleFactorGlobalPoint C x t ht))]
    [IsDiscreteValuationRing (C.X.presheaf.stalk
      (originalSurface_irreducibleFactorGlobalPoint C x t ht))] :
    ∃ hy :
      C.f (originalSurface_irreducibleFactorGlobalPoint C x t ht) =
        originalFiniteBasePrime v,
      originalVerticalWeil_globalOrder C v
        (originalSurface_irreducibleFactorGlobalPoint C x t ht) hy =
        ((UniqueFactorizationMonoid.factors
          (originalSurface_canonicalVerticalEquationAt C v x hx))
            .countP (fun s => Associated s t) : ℕ∞) := by
  let A := C.X.presheaf.stalk x
  let pi : A := originalSurface_canonicalVerticalEquationAt C v x hx
  let F : Multiset A := UniqueFactorizationMonoid.factors pi
  let P : PrimeSpectrum A :=
    ⟨Ideal.span {t},
      (Ideal.span_singleton_prime
        (I := (⊥ : Ideal A)) ht.ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp ht)⟩
  let y : C.X := originalSurface_irreducibleFactorGlobalPoint C x t ht
  let r : (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk (C.f x) :=
    hx.symm ▸ originalFinitePrime_baseStalkUniformizer v
  have hpi : pi ≠ 0 :=
    originalSurface_canonicalVerticalEquationAt_ne_zero C v x hx
  have htDiv : t ∣ pi :=
    UniqueFactorizationMonoid.dvd_of_mem_factors htFactor
  have htMem : (C.f.stalkMap x).hom r ∈ P.asIdeal := by
    change pi ∈ Ideal.span {t}
    obtain ⟨a, ha⟩ := htDiv
    exact Ideal.mem_span_singleton'.mpr ⟨a, ha.symm⟩
  have hrMax :
      IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
          (C.f x)) = Ideal.span {r} := by
    simpa only [hx] using
      originalFinitePrime_baseStalkUniformizer_generates v
  have hy : C.f y = originalFiniteBasePrime v := by
    calc
      C.f y = C.f x :=
        surfaceStalkPrime_globalPoint_over_base_of_uniformizer
          C.f x P r hrMax htMem
      _ = originalFiniteBasePrime v := hx
  let alpha :=
    originalSurface_stalkAtGlobalPrimeEquivLocalization C.X x P
  let hsp : y ⤳ x :=
    originalSurface_irreducibleFactorGlobalPoint_specializes
      C x t ht
  have hVerticalScalar :
      (C.X.presheaf.stalkSpecializes hsp).hom pi =
        (C.f.stalkMap y).hom
          (hy.symm ▸ originalFinitePrime_baseStalkUniformizer v) := by
    exact originalSurface_verticalUniformizer_specializes
      C v hsp hx hy
  have hLocalization :
      alpha ((C.X.presheaf.stalkSpecializes hsp).hom pi) =
        algebraMap A (Localization.AtPrime P.asIdeal) pi :=
    originalSurface_stalkLocalization_stalkSpecializes C.X x P pi
  have hScalarNaturality :
      alpha ((C.f.stalkMap y).hom
        (hy.symm ▸ originalFinitePrime_baseStalkUniformizer v)) =
        algebraMap A (Localization.AtPrime P.asIdeal) pi := by
    rw [← hVerticalScalar]
    exact hLocalization
  have hFactorsIrred : ∀ s ∈ F, Irreducible s :=
    fun s hs => UniqueFactorizationMonoid.irreducible_of_factor s hs
  obtain ⟨u : Aˣ, hu : F.prod * (u : A) = pi⟩ :=
    UniqueFactorizationMonoid.factors_prod hpi
  have hFactorization : pi = F.prod * (u : A) := hu.symm
  refine ⟨hy, ?_⟩
  exact originalVerticalWeil_globalOrder_eq_UFDfactorCount_of_stalkNaturality
    C v x hx t ht hy F hFactorsIrred u hFactorization
      hScalarNaturality

/-- Natural-number statement of the SAME source-geometric
Weil order/count identity. This is valid because the
original C.flat already proves the global DVR order is
finite, so the conversion from ℕ∞ to ℕ cannot mistake
infinity for zero. -/
theorem originalVerticalWeil_globalMultiplicity_eq_canonicalFactorCount
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x : C.X)
    (hx : C.f x = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk x)]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk x)]
    (t : C.X.presheaf.stalk x) (ht : Irreducible t)
    (htFactor : t ∈ UniqueFactorizationMonoid.factors
      (originalSurface_canonicalVerticalEquationAt C v x hx))
    [IsDomain (C.X.presheaf.stalk
      (originalSurface_irreducibleFactorGlobalPoint C x t ht))]
    [IsDiscreteValuationRing (C.X.presheaf.stalk
      (originalSurface_irreducibleFactorGlobalPoint C x t ht))] :
    ∃ hy :
      C.f (originalSurface_irreducibleFactorGlobalPoint C x t ht) =
        originalFiniteBasePrime v,
      originalVerticalWeil_globalMultiplicity C v
        (originalSurface_irreducibleFactorGlobalPoint C x t ht) hy =
        (UniqueFactorizationMonoid.factors
          (originalSurface_canonicalVerticalEquationAt C v x hx))
            .countP (fun s => Associated s t) := by
  obtain ⟨hy, horder⟩ :=
    originalVerticalWeil_globalOrder_eq_canonicalFactorMultiplicity
      C v x hx t ht htFactor
  refine ⟨hy, ?_⟩
  have hnat := originalVerticalWeil_globalMultiplicity_correct C v
    (originalSurface_irreducibleFactorGlobalPoint C x t ht) hy
  rw [hnat] at horder
  exact_mod_cast horder

end ArithCoh.Faltings.Calculus
