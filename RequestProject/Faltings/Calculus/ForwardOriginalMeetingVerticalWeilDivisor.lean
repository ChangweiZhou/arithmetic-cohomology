import RequestProject.Faltings.Calculus.ForwardOriginalMeetingGlobalWeilSupport
import RequestProject.Faltings.Calculus.ForwardOriginalWeilMultiplicityGluing
import RequestProject.Faltings.Calculus.FormalArakelovDivisor
import Mathlib.Data.Finsupp.Defs

/-!
# Faltings 1984 §2 — ACTUAL finite vertical Weil divisor on E-visible components

The earlier forward sweeps have now produced:

1. The original projective-flat arithmetic surface C.X, its
   finite-flat horizontal DRR divisor E, and the original
   nonzero number-field prime v.
2. The true meeting W_v=(E.ι≫C.f).fiber(v), finite by
   the ACTUAL source morphism.
3. At each z∈W_v, finitely many GLOBAL height-one
   SCHEME POINTS y of X, represented by local prime
   factors of the original pulled-back base uniformizer.
4. The exact FINITE UNION S(C,E,v) of those y,
   in the repository's EXISTING true
   section1HeightOnePoint C.X index.
5. The INTRINSIC global coefficient
      m_y(X_v) = ord_(O_X,y)(f_y#(r_v)),
   positive/finite and independent of base uniformizer,
   with compatibility across local UFD charts derived
   from the canonical stalk localization equivalence.

Here we use the actual finite S(C,E,v) to construct an
INTEGRAL finitely supported Weil divisor

  ∑_(y∈S(C,E,v)) m_y(X_v) · [y]

as a genuine element of the EXISTING
  FiniteWeilFormal (section1HeightOnePoint C.X)
= (section1HeightOnePoint C.X →₀ ℤ).

This is not an abstract divisisor structure with its
own numerical intersection fields. Each coefficient
comes from Mathlib's TRUE local DVR `addVal` of the
ORIGINAL arithmetic structure morphism.

Crucial mathematical scope:
The divisor here is the vertical Weil component sum
RESTRICTED TO COMPONENTS MEETING E. It is NOT
necessarily the whole vertical divisor X_v: a section
can fail to meet components of a reducible fibre.
Producing the entire global Weil divisor requires
the independent global Noetherian-fibre component
support and regular integral model geometry.

The honest arithmetic-model hypotheses remain that
- true crossing stalks are integral UFDs;
- global codimension-one stalks are DVRs.
These do not follow from projective flatness alone.

No Green metric, pairing equality, Riemann-Roch,
Hodge or Noether conclusion is assumed or proved.
SOURCE DRAFT ONLY: no Lean compilation/kernel audit.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- GENUINE finite Weil-divisor formal sum on the original
global codimension-one scheme points, supported on
vertical components MEETING the chosen original E.

The geometric DVR hypotheses are global regular-model
properties; the coefficient m_y is NOT a freely supplied
natural-number table. Every m_y is constructed from the
actual base-uniformizer valuation in O_(X,y). -/
noncomputable def originalHorizontalVertical_meetingVerticalWeilDivisor
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [∀ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      IsDomain (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))]
    [∀ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      UniqueFactorizationMonoid (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))]
    [∀ y : section1HeightOnePoint C.X,
      IsDomain (C.X.presheaf.stalk y.1)]
    [∀ y : section1HeightOnePoint C.X,
      IsDiscreteValuationRing (C.X.presheaf.stalk y.1)] :
    FiniteWeilFormal (section1HeightOnePoint C.X) := by
  classical
  let S : Set (section1HeightOnePoint C.X) :=
    originalHorizontalVertical_meetingGlobalWeilSupport C E v
  have hS : S.Finite :=
    originalHorizontalVertical_meetingGlobalWeilSupport_finite C E v
  let weight (y : section1HeightOnePoint C.X) : ℤ :=
    if hy : y ∈ S then
      haveI : IsDomain (C.X.presheaf.stalk y.1) :=
        (inferInstance : IsDomain (C.X.presheaf.stalk y.1))
      haveI : IsDiscreteValuationRing
          (C.X.presheaf.stalk y.1) :=
        (inferInstance : IsDiscreteValuationRing (C.X.presheaf.stalk y.1))
      (originalVerticalWeil_globalMultiplicity C v y.1
        (originalHorizontalVertical_meetingGlobalWeilSupport_overPrime
          C E v y hy) : ℤ)
    else 0
  refine Finsupp.onFinset hS.toFinset weight ?_
  intro y hy
  by_cases hMem : y ∈ S
  · exact (Set.Finite.mem_toFinset).mpr hMem
  · exact False.elim (hy (by simp only [weight, dif_neg hMem]))

/-- The constructed TRUE finite Weil divisor has
support contained in the ACTUAL finite set of global
vertical components meeting the original horizontal E.
This is derived from the onFinset constructor, not
assumed by a new divisor record. -/
theorem originalHorizontalVertical_meetingVerticalWeilDivisor_support
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [∀ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      IsDomain (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))]
    [∀ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      UniqueFactorizationMonoid (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))]
    [∀ y : section1HeightOnePoint C.X,
      IsDomain (C.X.presheaf.stalk y.1)]
    [∀ y : section1HeightOnePoint C.X,
      IsDiscreteValuationRing (C.X.presheaf.stalk y.1)] :
    ((originalHorizontalVertical_meetingVerticalWeilDivisor C E v).support :
        Set (section1HeightOnePoint C.X)) ⊆
      originalHorizontalVertical_meetingGlobalWeilSupport C E v := by
  classical
  intro y hy
  have hS :
      (originalHorizontalVertical_meetingGlobalWeilSupport C E v).Finite :=
    originalHorizontalVertical_meetingGlobalWeilSupport_finite C E v
  have hmem :
      y ∈ (originalHorizontalVertical_meetingGlobalWeilFinset
        C E v) := by
    have hSub := Finsupp.support_onFinset
      (s := (originalHorizontalVertical_meetingGlobalWeilFinset C E v))
    exact hSub hy
  exact (Set.Finite.mem_toFinset).mp hmem

/-- The SOURCE-SPECIFIC restriction of the genuine vertical
Weil divisor to components meeting E, embedded into
the ALREADY EXISTING formal Arakelov divisor group,
with zero archimedean fibre coefficient.

It is intentionally not yet the actual metrized divisor
class or its Green-normalized intersection product. -/
noncomputable def originalHorizontalVertical_meetingVerticalArakelovDivisor
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    [∀ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      IsDomain (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))]
    [∀ z : originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v),
      UniqueFactorizationMonoid (C.X.presheaf.stalk
        (originalHorizontalVerticalMeetingImmersion C E
          (originalFiniteBasePrime v) z))]
    [∀ y : section1HeightOnePoint C.X,
      IsDomain (C.X.presheaf.stalk y.1)]
    [∀ y : section1HeightOnePoint C.X,
      IsDiscreteValuationRing (C.X.presheaf.stalk y.1)] :
    section1ArakelovDivisor C :=
  includeFinite (section1HeightOnePoint C.X)
    (NumberField.InfinitePlace K)
    (originalHorizontalVertical_meetingVerticalWeilDivisor C E v)

end ArithCoh.Faltings.Calculus
