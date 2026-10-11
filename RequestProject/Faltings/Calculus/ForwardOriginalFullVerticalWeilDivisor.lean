import RequestProject.Faltings.Calculus.ForwardOriginalFullVerticalFibreComponents
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalGlobalWeilOrder
import RequestProject.Faltings.Calculus.Section1SurfaceGeometryReverse
import RequestProject.Faltings.Calculus.FormalArakelovDivisor
import Mathlib.Data.Finsupp.Defs
import Mathlib.Topology.Sober

/-!
# Faltings §2 — FULL vertical Weil divisor, not merely components meeting E

The previous file constructed the actual finite set of ALL
irreducible components of the original geometric special
fibre X_v, independently of any horizontal divisor E.

Its irreducible-component generic points in X_v map under
the true closed immersion j_v:X_v→X to true points of X.

Here we construct a single intrinsic FINITE WEIL DIVISOR

  X_v^(Weil) = Σ_(η ∈ IrrComp(X_v)) m_(j_v η) [j_v η]

in the repo's EXISTING finite-support integral divisor
type FiniteWeilFormal (section1HeightOnePoint C.X).

The coefficient of each actual global height-one point
is the DVR valuation of the ACTUAL number-field base
uniformizer in the original stalk O_X,y, previously
defined as originalVerticalWeil_globalMultiplicity.

The geometrically honest regular-model hypotheses are:
 (1) each GENERIC POINT of an actual irreducible component
     of X_v gives a codimension-one point of X;
 (2) the true O_X,y at global height-one points is an
     integral DVR. These are not consequences of
     projective flatness alone and must eventually be
     derived from the chosen regular integral model.

There is NO assumption that all components meet a
chosen horizontal E; no freely chosen finite Weil
component index or numerical multiplicity table;
and no arithmetic intersection identity is passed
as a premise.

These global components are canonically indexed by
their actual scheme points, so overlapping affine
charts cannot double-count a component.

Lean SOURCE WIP, deliberately uncompiled.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The actual generic point of an original geometric
special-fibre component, viewed in the scheme X.
No chosen Weil divisor label appears. -/
noncomputable def originalVerticalFibre_genericPointToGlobal
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (η : genericPoints (C.f.fiber (originalFiniteBasePrime v))) : C.X :=
  C.f.fiberι (originalFiniteBasePrime v) η.1

/-- The precise true regular-model codimension-one
predecessor: EACH generic point of an irreducible
component of the actual special fibre has a
one-dimensional local ring in the original total space.

For a regular integral surface flat over a DVR this
holds geometrically. It is kept explicit rather than
claimed from merely projective-flat curve data. -/
def OriginalVerticalGenericCodimensionOne
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ η : genericPoints (C.f.fiber (originalFiniteBasePrime v)),
    ringKrullDim
      (C.X.presheaf.stalk
        (originalVerticalFibre_genericPointToGlobal C v η)) = 1

/-- The literal reverse-sweep GLOBAL height-one point
attached to any genuine special-fibre component. -/
noncomputable def originalVerticalFibre_componentWeilPoint
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hCodim : OriginalVerticalGenericCodimensionOne C v)
    (η : genericPoints (C.f.fiber (originalFiniteBasePrime v))) :
    section1HeightOnePoint C.X :=
  ⟨originalVerticalFibre_genericPointToGlobal C v η,
    hCodim η⟩

/-- No TWO distinct geometric generic points of the
original special fibre can be mistaken for one global
Weil component, because the ORIGINAL fibre inclusion
is a closed immersion and hence injective on points. -/
theorem originalVerticalFibre_componentWeilPoint_injective
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hCodim : OriginalVerticalGenericCodimensionOne C v) :
    Function.Injective
      (originalVerticalFibre_componentWeilPoint C v hCodim) := by
  let j := C.f.fiberι (originalFiniteBasePrime v)
  letI : IsClosedImmersion j :=
    originalVerticalFibre_isClosedImmersion C v
  intro η η' h
  apply Subtype.ext
  apply j.isEmbedding.injective
  exact congrArg Subtype.val h

/-- FULL finite global height-one component support,
independent of E, indexed by the ACTUAL fibre. -/
def originalVerticalFibre_fullWeilSupport
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hCodim : OriginalVerticalGenericCodimensionOne C v) :
    Set (section1HeightOnePoint C.X) :=
  Set.range (originalVerticalFibre_componentWeilPoint C v hCodim)

/-- The FULL Weil support is finite from the ORIGINAL
Noetherian special fibre and the sober correspondence.
It is not an artificial finite-support assumption. -/
theorem originalVerticalFibre_fullWeilSupport_finite
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hCodim : OriginalVerticalGenericCodimensionOne C v) :
    (originalVerticalFibre_fullWeilSupport C v hCodim).Finite := by
  haveI : Finite
      (genericPoints (C.f.fiber (originalFiniteBasePrime v))) :=
    (originalVerticalFibre_genericPoints_finite C v).to_subtype
  unfold originalVerticalFibre_fullWeilSupport
  exact Set.finite_range _

/-- Every one of the FULL set of vertical components
maps to the TRUE chosen base point v. No horizontal
component can be introduced into the sum. -/
theorem originalVerticalFibre_fullWeilSupport_overPrime
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hCodim : OriginalVerticalGenericCodimensionOne C v)
    (y : section1HeightOnePoint C.X)
    (hy : y ∈ originalVerticalFibre_fullWeilSupport C v hCodim) :
    C.f y.1 = originalFiniteBasePrime v := by
  obtain ⟨η, rfl⟩ := hy
  exact originalVerticalFibre_allGlobalComponentPoints_overPrime
    C v (originalVerticalFibre_genericPointToGlobal C v η)
    ⟨η.1, η.2, rfl⟩

/-- Derived finite set of ALL global vertical Weil
components of the entire original special fibre. -/
noncomputable def originalVerticalFibre_fullWeilFinset
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hCodim : OriginalVerticalGenericCodimensionOne C v) :
    Finset (section1HeightOnePoint C.X) :=
  (originalVerticalFibre_fullWeilSupport_finite C v hCodim).toFinset

/-- ACTUAL full Weil divisor of the ORIGINAL nonzero
special fibre, as a Finsupp with integral coefficients
computed from the true GLOBAL DVR stalk orders.

Unlike the preceding E-visible construction, this sums
over EVERY geometric irreducible component of X_v.
There are no arbitrary multiplicity coefficients.
-/
noncomputable def originalVerticalFibre_fullWeilDivisor
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hCodim : OriginalVerticalGenericCodimensionOne C v)
    [∀ y : section1HeightOnePoint C.X,
      IsDomain (C.X.presheaf.stalk y.1)]
    [∀ y : section1HeightOnePoint C.X,
      IsDiscreteValuationRing (C.X.presheaf.stalk y.1)] :
    FiniteWeilFormal (section1HeightOnePoint C.X) := by
  classical
  let S := originalVerticalFibre_fullWeilSupport C v hCodim
  let hS : S.Finite :=
    originalVerticalFibre_fullWeilSupport_finite C v hCodim
  let weight : section1HeightOnePoint C.X → ℤ := fun y =>
    if hy : y ∈ S then
      (originalVerticalWeil_globalMultiplicity C v y.1
        (originalVerticalFibre_fullWeilSupport_overPrime
          C v hCodim y hy) : ℤ)
    else 0
  exact Finsupp.onFinset hS.toFinset weight (by
    intro y hy
    by_cases hMem : y ∈ S
    · exact (Set.Finite.mem_toFinset).mpr hMem
    · exact False.elim (hy (by simp only [weight, dif_neg hMem])))

/-- The genuine Weil divisor's coefficients VANISH
outside the geometrically proved finite full component
support. No compactness or finite support condition
is an extra hypothesis of the divisor constructor. -/
theorem originalVerticalFibre_fullWeilDivisor_support_subset
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hCodim : OriginalVerticalGenericCodimensionOne C v)
    [∀ y : section1HeightOnePoint C.X,
      IsDomain (C.X.presheaf.stalk y.1)]
    [∀ y : section1HeightOnePoint C.X,
      IsDiscreteValuationRing (C.X.presheaf.stalk y.1)] :
    ((originalVerticalFibre_fullWeilDivisor C v hCodim).support :
        Set (section1HeightOnePoint C.X)) ⊆
      originalVerticalFibre_fullWeilSupport C v hCodim := by
  classical
  intro y hy
  by_contra hOutside
  have hzero :
      originalVerticalFibre_fullWeilDivisor C v hCodim y = 0 := by
    simp [originalVerticalFibre_fullWeilDivisor, hOutside]
  exact (Finsupp.mem_support_iff.mp hy) hzero

/-- The full original vertical Weil divisor, inserted
into the EXISTING arithmetic-divisor group with
zero archimedean component. This is NOT a chosen
Green-normalized arithmetic divisor, and it is
not an arithmetic intersection-pairing theorem. -/
noncomputable def originalVerticalFibre_fullArakelovDivisor
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hCodim : OriginalVerticalGenericCodimensionOne C v)
    [∀ y : section1HeightOnePoint C.X,
      IsDomain (C.X.presheaf.stalk y.1)]
    [∀ y : section1HeightOnePoint C.X,
      IsDiscreteValuationRing (C.X.presheaf.stalk y.1)] :
    section1ArakelovDivisor C :=
  includeFinite (section1HeightOnePoint C.X)
    (NumberField.InfinitePlace K)
    (originalVerticalFibre_fullWeilDivisor C v hCodim)

end ArithCoh.Faltings.Calculus
