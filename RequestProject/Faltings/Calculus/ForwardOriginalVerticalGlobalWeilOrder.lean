import RequestProject.Faltings.Calculus.ForwardOriginalVerticalGlobalComponentSupport
import RequestProject.Faltings.Calculus.ForwardOriginalBaseStalkUniformizer
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.IsPrincipal

/-!
# Faltings 1984 §2 — intrinsic GLOBAL vertical Weil coefficients by DVR order

A local UFD factorization π_x=u∏t_i^m_i produces
multiplicities at an intersection point x. To GLOBALIZE
the multiplicities consistently across different x, the
correct invariant belongs to a global codimension-one
point y of the arithmetic surface X, not to a chosen
factorization in a nearby stalk.

Let C:X→Spec(O_K) be the ORIGINAL arithmetic surface and
let v be a nonzero finite prime. At a genuine global point
y with C.f(y)=v whose ORIGINAL local ring O_(X,y) is a
discrete valuation ring, define

   m_y(X_v) := ord_(O_X,y)((C.f.stalkMap y)(r_v))

where r_v is the already constructed regular uniformizer
of the ACTUAL number-field base stalk O_(Spec O_K,v).

This is NOT an abstract Weil multiplicity field: it is
Mathlib's `IsDiscreteValuationRing.addVal` applied to the
true ORIGINAL scheme-theoretic local ring and structure
morphism. It is finite by flatness of C and positive
because the base uniformizer is a nonunit at every point
over v.

The definition is INDEPENDENT OF THE BASE UNIFORMIZER:
any two choices generating the original maximal ideal
are associated; their images under the local ring map
differ by a unit, and the discrete valuation is invariant
under unit multiplication. Thus there is a genuine
chart-independent NUMERICAL coefficient attached to y.

The key remaining comparison is to show the exponent of
each UFD factor t in O_X,x equals this intrinsic order
in O_X,y for y=fromSpecStalk_x((t)); that requires the
canonical localization identification between the two
original surface stalks, not a supplied numerical formula.
Likewise the DVR hypothesis needs to be derived from a
REGULAR INTEGRAL arithmetic-surface model; a merely
projective-flat curve does not imply it.

SOURCE WIP ONLY. No Lean builds or kernel claims.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- Intrinsic original vertical Weil coefficient at the
GLOBAL scheme point y, for a finite place v of K.
The local parameter is obtained from the ACTUAL base
DVR, transported by the factual equation C.f(y)=v.

The coefficient is an extended natural number until
finiteness is proved separately. -/
noncomputable def originalVerticalWeil_globalOrder
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (y : C.X)
    (hy : C.f y = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk y)]
    [IsDiscreteValuationRing (C.X.presheaf.stalk y)] : ℕ∞ :=
  IsDiscreteValuationRing.addVal (C.X.presheaf.stalk y)
    ((C.f.stalkMap y).hom
      (hy.symm ▸ originalFinitePrime_baseStalkUniformizer v))

/-- For the ORIGINAL flat arithmetic surface, the true base
uniformizer remains a NONZERO element of every surface stalk.
Hence its global DVR order is finite; no hFiniteOrder is
passed to the caller. -/
theorem originalVerticalWeil_globalOrder_ne_top
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (y : C.X)
    (hy : C.f y = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk y)]
    [IsDiscreteValuationRing (C.X.presheaf.stalk y)] :
    originalVerticalWeil_globalOrder C v y hy ≠ ⊤ := by
  let r : (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk (C.f y) :=
    hy.symm ▸ originalFinitePrime_baseStalkUniformizer v
  have hr : IsRegular r := by
    subst r
    simpa only [hy] using originalFinitePrime_baseStalkUniformizer_regular v
  have hNonzero :
      originalSurface_verticalBaseStalkScalar C y r ≠ 0 :=
    originalSurface_verticalBaseStalkScalar_ne_zero C y r hr
  change IsDiscreteValuationRing.addVal (C.X.presheaf.stalk y)
    ((C.f.stalkMap y).hom r) ≠ ⊤
  exact (IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr hNonzero

/-- The original global vertical Weil coefficient is POSITIVE
at a true vertical DVR point: r_v lies in the base maximal
ideal, and the original scheme stalk map is a local homomorphism,
so its image is a nonunit. The DVR valuation of a nonunit
is positive. -/
theorem originalVerticalWeil_globalOrder_pos
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (y : C.X)
    (hy : C.f y = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk y)]
    [IsDiscreteValuationRing (C.X.presheaf.stalk y)] :
    0 < originalVerticalWeil_globalOrder C v y hy := by
  let r : (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk (C.f y) :=
    hy.symm ▸ originalFinitePrime_baseStalkUniformizer v
  have hrMem :
      r ∈ IsLocalRing.maximalIdeal
        ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk (C.f y)) := by
    simpa only [hy] using
      (show originalFinitePrime_baseStalkUniformizer v ∈
          IsLocalRing.maximalIdeal
            ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
              (originalFiniteBasePrime v)) from by
        rw [originalFinitePrime_baseStalkUniformizer_generates v]
        exact Ideal.subset_span (Set.mem_singleton _))
  have hπMem :
      (C.f.stalkMap y).hom r ∈
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk y) :=
    IsLocalRing.map_nonunit (C.f.stalkMap y).hom r hrMem
  have hNotUnit :
      ¬ IsUnit ((C.f.stalkMap y).hom r) := by
    simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hπMem
  have hOrderNeZero :
      originalVerticalWeil_globalOrder C v y hy ≠ 0 := by
    intro hZero
    have hUnit : IsUnit ((C.f.stalkMap y).hom r) :=
      (IsDiscreteValuationRing.addVal_eq_zero_iff).mp hZero
    exact hNotUnit hUnit
  exact (pos_iff_ne_zero).mpr hOrderNeZero

/-- A genuine natural-number multiplicity at a global
vertical DVR point, with no dangerous interpretation
of toNat(⊤)=0 because finiteness is ALREADY DERIVED. -/
noncomputable def originalVerticalWeil_globalMultiplicity
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (y : C.X)
    (hy : C.f y = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk y)]
    [IsDiscreteValuationRing (C.X.presheaf.stalk y)] : ℕ :=
  (originalVerticalWeil_globalOrder C v y hy).toNat

theorem originalVerticalWeil_globalMultiplicity_correct
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (y : C.X)
    (hy : C.f y = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk y)]
    [IsDiscreteValuationRing (C.X.presheaf.stalk y)] :
    originalVerticalWeil_globalOrder C v y hy =
      (originalVerticalWeil_globalMultiplicity C v y hy : ℕ∞) := by
  exact ((ENat.coe_toNat_eq_self).mpr
    (originalVerticalWeil_globalOrder_ne_top C v y hy)).symm

/-- The original global Weil order does NOT depend on which
base uniformizer generates the TRUE Dedekind-local maximal
ideal. It is invariant under multiplication by the image
of an actual UNIT in the original base local ring, by
the pinned DVR addVal_mul and addVal_eq_zero_of_unit.

This is the first chart-INDEPENDENCE theorem for the
geometric vertical Weil coefficient, and assumes no
global intersection number or formal divisor equality. -/
theorem originalVerticalWeil_globalOrder_uniformizer_independent
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (y : C.X)
    (hy : C.f y = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk y)]
    [IsDiscreteValuationRing (C.X.presheaf.stalk y)]
    (r s : (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      (originalFiniteBasePrime v))
    (hr : IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
        (originalFiniteBasePrime v)) = Ideal.span {r})
    (hs : IsLocalRing.maximalIdeal
      ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
        (originalFiniteBasePrime v)) = Ideal.span {s}) :
    IsDiscreteValuationRing.addVal (C.X.presheaf.stalk y)
      ((C.f.stalkMap y).hom (hy.symm ▸ r)) =
    IsDiscreteValuationRing.addVal (C.X.presheaf.stalk y)
      ((C.f.stalkMap y).hom (hy.symm ▸ s)) := by
  have hAssociated : Associated r s :=
    Ideal.span_singleton_eq_span_singleton.mp (hr.symm.trans hs)
  obtain ⟨u, hu : r * (u :
      (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
        (originalFiniteBasePrime v)) = s⟩ := hAssociated
  let r' : (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk (C.f y) :=
    hy.symm ▸ r
  let s' : (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk (C.f y) :=
    hy.symm ▸ s
  let u' : ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk (C.f y))ˣ :=
    hy.symm ▸ u
  have hMul : r' * (u' :
      (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk (C.f y)) = s' := by
    simpa [r', s', u'] using (hy.symm ▸ hu)
  let φ := (C.f.stalkMap y).hom
  have huUnit : IsUnit (φ (u' :
      (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk (C.f y))) :=
    IsUnit.map φ u'.isUnit
  calc
    IsDiscreteValuationRing.addVal (C.X.presheaf.stalk y) (φ r') =
        IsDiscreteValuationRing.addVal (C.X.presheaf.stalk y)
          (φ s') := by
      rw [← hMul, map_mul, IsDiscreteValuationRing.addVal_mul]
      rw [(IsDiscreteValuationRing.addVal_eq_zero_iff).mpr huUnit]
      simp

end ArithCoh.Faltings.Calculus
