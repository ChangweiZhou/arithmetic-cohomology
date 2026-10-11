import RequestProject.Faltings.Calculus.ForwardFiniteClosedIntersectionSupport
import RequestProject.Faltings.Calculus.ForwardVerticalFibreIdealSupport
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Topology.Sober

/-!
# Faltings §2: ALL irreducible components of the ORIGINAL special fibre

The earlier E-visible vertical Weil divisor only included
components meeting the chosen horizontal DRR divisor E.
That is NOT the same as the full vertical fibre: a
horizontal section can miss components of a reducible
special fibre.

Here we construct the FULL component support directly
from the ORIGINAL scheme-theoretic special fibre

  X_v := C.f.fiber (originalFiniteBasePrime v).

Crucially, its finiteness is PROVED from original geometry:
- C.X is Noetherian from the existing projective/proper
  and finite-type producer;
- the genuine X_v -> C.X is a closed immersion, hence
  X_v is locally Noetherian;
- X_v is compact, as a closed subscheme of compact C.X;
- pinned Mathlib's NoetherianSpace theorem makes ALL
  irreducible components finite;
- pinned Sober identifies those components with their
  unique generic scheme points.

The result is a FINITE SET of true global X points,
obtained by mapping ALL generic points of X_v through
its actual closed immersion.

No regularity, intersection pairing, local UFD factors,
hKernel, horizontal divisor E, numerical Weil weights,
or arbitrary finite component index is an input.

The codimension-one and multiplicity statements are
separate genuine regular/integral-model geometry and
will be attached in subsequent modules. This file
establishes the geometrically correct full-fibre SUPPORT.

Lean SOURCE-ONLY WIP; no compilation/kernel check.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The ENTIRE ORIGINAL special fibre is Noetherian.
It is an actual closed subscheme of the original
Noetherian projective-flat arithmetic surface. -/
theorem originalVerticalFibre_isNoetherianScheme
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsNoetherian (C.f.fiber (originalFiniteBasePrime v)) := by
  let vp := originalFiniteBasePrime v
  let j := C.f.fiberι vp
  letI : IsNoetherian C.X :=
    projectiveCurve_noetherianScheme C
  letI : IsClosedImmersion j :=
    originalVerticalFibre_isClosedImmersion C v
  letI : IsLocallyNoetherian (C.f.fiber vp) :=
    LocallyOfFiniteType.isLocallyNoetherian j
  letI : CompactSpace (C.f.fiber vp) :=
    j.isClosedEmbedding.compactSpace
  exact {}

/-- The true fibre has only FINITELY MANY irreducible
components, including components NOT meeting any
chosen horizontal Cartier divisor. -/
theorem originalVerticalFibre_irreducibleComponents_finite
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (irreducibleComponents
      (C.f.fiber (originalFiniteBasePrime v))).Finite := by
  letI : IsNoetherian (C.f.fiber (originalFiniteBasePrime v)) :=
    originalVerticalFibre_isNoetherianScheme C v
  exact finite_irreducibleComponents_of_isNoetherian

/-- The generic points of ALL irreducible components of
the ORIGINAL scheme-theoretic fibre form a finite SET.
No chosen irreducible-component enumeration is supplied. -/
theorem originalVerticalFibre_genericPoints_finite
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (genericPoints
      (C.f.fiber (originalFiniteBasePrime v))).Finite := by
  exact genericPoints.finite
    (originalVerticalFibre_irreducibleComponents_finite C v)

/-- The complete original vertical component support,
as ACTUAL points of the ORIGINAL arithmetic surface.
It maps ALL generic points of X_v through the TRUE
closed immersion X_v -> C.X; it is independent of E. -/
def originalVerticalFibre_allGlobalComponentPoints
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Set C.X :=
  C.f.fiberι (originalFiniteBasePrime v) ''
    genericPoints (C.f.fiber (originalFiniteBasePrime v))

/-- TRUE full vertical global component-point support
is FINITE, proved from Noetherian fibre geometry. -/
theorem originalVerticalFibre_allGlobalComponentPoints_finite
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (originalVerticalFibre_allGlobalComponentPoints C v).Finite := by
  unfold originalVerticalFibre_allGlobalComponentPoints
  exact (originalVerticalFibre_genericPoints_finite C v).image _

/-- These TRUE global component points are supported
on the ORIGINAL closed fibre over v. Unlike a
selected E-visible subset, this is the whole finite
set of irreducible-component generic points. -/
theorem originalVerticalFibre_allGlobalComponentPoints_overPrime
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (y : C.X)
    (hy : y ∈ originalVerticalFibre_allGlobalComponentPoints C v) :
    C.f y = originalFiniteBasePrime v := by
  rcases hy with ⟨z, -, rfl⟩
  let vp := originalFiniteBasePrime v
  have hSquare :
      C.f.fiberι vp ≫ C.f =
        CategoryTheory.Limits.pullback.snd C.f
          ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField vp) ≫
        ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField vp) := by
    simpa only [Scheme.Hom.fiberι] using
      (CategoryTheory.Limits.pullback.condition
        C.f ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField vp)).symm
  have hz := congrArg
    (fun f : C.f.fiber vp ⟶ Spec (CommRingCat.of (𝓞 K)) =>
      f z) hSquare
  simpa only [Scheme.Hom.comp_apply,
    Scheme.fromSpecResidueField_apply] using hz

/-- A derived FINSET of all the ORIGINAL vertical
component generic points of X_v, without E-visibility
restrictions or hypothetical component labels. -/
noncomputable def originalVerticalFibre_allGlobalComponentFinset
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Finset C.X :=
  (originalVerticalFibre_allGlobalComponentPoints_finite C v).toFinset

/-- The finite indexing set is EXACTLY the actual
full-fibre generic-point image, not a superset. -/
theorem originalVerticalFibre_allGlobalComponentFinset_coe
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (originalVerticalFibre_allGlobalComponentFinset C v : Set C.X) =
      originalVerticalFibre_allGlobalComponentPoints C v :=
  Set.Finite.coe_toFinset
    (originalVerticalFibre_allGlobalComponentPoints_finite C v)

end ArithCoh.Faltings.Calculus
