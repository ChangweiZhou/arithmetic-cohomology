import RequestProject.Faltings.Calculus.ForwardOriginalVerticalFactorExhaustive
import RequestProject.Faltings.Calculus.ForwardOriginalMeetingBaseUniformizer
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalGlobalFactorPoints
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Faltings §2: FINITENESS of the genuine global vertical height-one components through x

At an original arithmetic surface point x, let π∈O_X,x be the
actual pullback of the nonzero base uniformizer. The relevant
vertical irreducible components are NOT an arbitrary finite
index set; they correspond to height-one prime ideals
P⊂O_X,x containing π.

The preceding source sweep established:
- π≠0 from the original projective-flat surface geometry;
- for an integral Noetherian UFD stalk, every height-one
  prime P containing π is the ideal of an irreducible factor
  t of π;
- the canonical Spec(O_X,x)→X sends P to an actual
  GLOBAL scheme point y specializing to x;
- if π comes from the original base uniformizer, then
  C.f(y)=v, so y is VERTICAL.

This file constructs the intrinsic set of those genuine
global scheme points and proves it FINITE:
  V_x(π) = {fromSpecStalk_x(P) | ht(P)=1, π∈P}
         ⊆ image( finite canonical UFD factors of π ).

The proof depends on pinned Mathlib's actual finite multiset
of irreducible factors and its existence/uniqueness theorem;
it never assumes a finite list of component labels or
an equality of intersection pairings.

This is the local-to-GLOBAL POINT support theorem. To obtain
a global Weil divisor of X_v, one still must transport these
points and their orders consistently across different x,
and prove ht(P)=codim_X(y) in the original scheme.

Source-level Lean WIP. User requested no compilation.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- INTRINSIC global scheme points produced by height-one
prime ideals of the ACTUAL arithmetic surface stalk O_X,x
containing the true vertical equation π. Unlike an
arbitrary Finset index, this set has its component meaning
from honest original scheme and ring-theoretic geometry. -/
def originalSurface_verticalHeightOneGlobalPointSet
    (C : ProjectiveFlatRelativeCurve K)
    (x : C.X)
    (π : C.X.presheaf.stalk x) : Set C.X :=
  {y | ∃ P : PrimeSpectrum (C.X.presheaf.stalk x),
    P.asIdeal.height = 1 ∧ π ∈ P.asIdeal ∧
    y = surfaceStalkPrime_globalPoint C.X x P}

/-- The set of TRUE global scheme points whose corresponding
local prime at x has height one and contains nonzero π
is FINITE when the ORIGINAL surface stalk is a Noetherian UFD.

The proof uses the canonical finite multiset of UFD factors:
every height-one P above π is a factor-principal ideal,
and associated factors map to the SAME original global
scheme point. -/
theorem originalSurface_verticalHeightOneGlobalPointSet_finite
    (C : ProjectiveFlatRelativeCurve K)
    (x : C.X)
    [IsDomain (C.X.presheaf.stalk x)]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk x)]
    (π : C.X.presheaf.stalk x)
    (hπ : π ≠ 0) :
    (originalSurface_verticalHeightOneGlobalPointSet C x π).Finite := by
  classical
  let A := C.X.presheaf.stalk x
  letI : IsNoetherianRing A :=
    projectiveCurve_stalk_noetherian C x
  let f : Multiset A := UniqueFactorizationMonoid.factors π
  let globalOfFactor : A → C.X := fun t =>
    if ht : Irreducible t then
      originalSurface_irreducibleFactorGlobalPoint C x t ht
    else x
  have hFiniteImage :
      (globalOfFactor '' (↑f.toFinset : Set A)).Finite :=
    (Set.Finite.ofFinset f.toFinset (by simp)).image globalOfFactor
  apply hFiniteImage.subset
  intro y hy
  obtain ⟨P, hHeight, hMem, rfl⟩ := hy
  obtain ⟨t, ht, htDiv, hIdeal⟩ :=
    noetherianUFD_heightOnePrime_over_eq_irreducibleFactor
      A π hπ P.asIdeal hHeight hMem
  obtain ⟨t', ht'Factor, hAssoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_factors_of_dvd hπ ht htDiv
  have ht' : Irreducible t' :=
    UniqueFactorizationMonoid.irreducible_of_factor t' ht'Factor
  have hPrincipal :
      Ideal.span ({t} : Set A) =
        Ideal.span ({t'} : Set A) :=
    Ideal.span_singleton_eq_span_singleton.mpr hAssoc
  have hPrimeEq :
      P = (⟨Ideal.span {t'},
        (Ideal.span_singleton_prime
          (I := (⊥ : Ideal A)) ht'.ne_zero).mpr
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp ht')⟩ :
            PrimeSpectrum A) := by
    apply PrimeSpectrum.ext
    exact hIdeal.symm.trans hPrincipal
  refine ⟨t', by simpa only [Multiset.mem_toFinset] using ht'Factor, ?_⟩
  change globalOfFactor t' =
    surfaceStalkPrime_globalPoint C.X x P
  simp only [globalOfFactor, dif_pos ht']
  rw [hPrimeEq]
  rfl

/-- For the ACTUAL source arithmetic surface, the candidate
global vertical height-one points through a true H×V
meeting are finite, with π derived from the original
number-field base uniformizer rather than chosen. -/
theorem originalHorizontalVertical_heightOneGlobalPoints_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v))
    [IsDomain (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z))]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z))] :
    (originalSurface_verticalHeightOneGlobalPointSet C
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z)
      (originalHorizontalVertical_actualBaseEquation C E v z)).Finite := by
  exact originalSurface_verticalHeightOneGlobalPointSet_finite C
    (originalHorizontalVerticalMeetingImmersion C E
      (originalFiniteBasePrime v) z)
    (originalHorizontalVertical_actualBaseEquation C E v z)
    (originalHorizontalVertical_actualBaseEquation_ne_zero C E v z)

/-- Every actual global candidate point in this finite set
lies ON the original vertical fibre above v and is a
generization of the true H×V intersection point z.

This is deduced from the pinned natural stalk-square and the
genuine DVR-local uniformizer construction. No assumed
support equality or global component index is used. -/
theorem originalHorizontalVertical_heightOneGlobalPoints_supported
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)) :
    originalSurface_verticalHeightOneGlobalPointSet C
      (originalHorizontalVerticalMeetingImmersion C E
        (originalFiniteBasePrime v) z)
      (originalHorizontalVertical_actualBaseEquation C E v z) ⊆
    (C.f ⁻¹' ({originalFiniteBasePrime v} :
      Set (Spec (CommRingCat.of (𝓞 K))))) ∩
    {y : C.X | y ⤳ originalHorizontalVerticalMeetingImmersion C E
      (originalFiniteBasePrime v) z} := by
  intro y hy
  let vp := originalFiniteBasePrime v
  let x := originalHorizontalVerticalMeetingImmersion C E vp z
  let r := originalHorizontalVertical_baseUniformizer C E v z
  obtain ⟨P, -, hπMem, rfl⟩ := hy
  have hbase :
      C.f (surfaceStalkPrime_globalPoint C.X x P) = vp := by
    have hmax := originalHorizontalVertical_baseUniformizer_generates C E v z
    have hx := originalHorizontalVertical_basePoint_eq C E v z
    calc
      C.f (surfaceStalkPrime_globalPoint C.X x P) = C.f x :=
        surfaceStalkPrime_globalPoint_over_base_of_uniformizer
          C.f x P r hmax hπMem
      _ = vp := hx
  exact ⟨Set.mem_singleton_iff.mpr hbase,
    surfaceStalkPrime_globalPoint_specializes C.X x P⟩

end ArithCoh.Faltings.Calculus
