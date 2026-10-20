import SourceThetaDataCarrier
import ActualOriginalThetaResidueFibres
import Mathlib.CategoryTheory.Conj

/-!
# Genuine geometric fiber paths and the native etale decomposition homomorphism

A path is a natural isomorphism of the ACTUAL full finite-etale fiber functors,
from the original marked residue point to the original generic point. This is
the precise standard SGA1 geometric-path input. Its existence is not replaced
by an arbitrary GK->Pi map. Native GK action is already constructed on true
cover fibers, and is transported along that same path then through the EXISTING
native etale comparison. Canonical eta, H lifts, constant-cover/arithmetic
projection identification, and all-log theta/q comparison are not assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaResiduePaths
open NumberField CategoryTheory Iut.Anabelian Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResidueFibres
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D) (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)
variable (S : OriginalPointResidue h27 D w htwo hw z j)

/-- Original generic geometric-point fiber functor on ALL original covers. -/
abbrev genericFibre : Covers h27 D w ⥤ Type u :=
  etaleFibre (nativeAffine h27 D w).R (nativeAffine h27 D w).A (nativeAffine h27 D w).Ω

/-- The genuine geometric path type; both endpoints and every cover arrow are fixed. -/
abbrev GeometricPath := fibre h27 D w htwo hw z j S ≅ genericFibre h27 D w

/-- Actual path transport, constructed by restricting along the identity cover functor. -/
def pathTransport (gamma : GeometricPath h27 D w htwo hw z j S) :
    FibreAut (fibre h27 D w htwo hw z j S) →* FibreAut (genericFibre h27 D w) :=
  FibreAut.restrict (𝟭 (Covers h27 D w))
    ((Functor.leftUnitor (fibre h27 D w htwo hw z j S)) ≪≫ gamma)

/-- Real geometric path transport is continuous in the full actual fiber topologies. -/
theorem pathTransport_continuous (gamma : GeometricPath h27 D w htwo hw z j S) :
    Continuous (pathTransport h27 D w htwo hw z j S gamma) :=
  FibreAut.continuous_restrict _ _

/-- The derived native generic action; no independent GK->Pi choice. -/
def genericAction (gamma : GeometricPath h27 D w htwo hw z j S) :
    GK h27 D w →* FibreAut (genericFibre h27 D w) :=
  (pathTransport h27 D w htwo hw z j S gamma).comp
    (evaluationAction h27 D w htwo hw z j S)

/-- Literal conjugation of actual field action on every true cover fiber. -/
theorem genericAction_app (gamma : GeometricPath h27 D w htwo hw z j S)
    (sigma : GK h27 D w) (X : Covers h27 D w)
    (t : (genericFibre h27 D w).obj X) :
    (genericAction h27 D w htwo hw z j S gamma sigma).app X t =
      gamma.hom.app X (evaluationGaloisMap h27 D w
        (point h27 D w htwo hw z j S) sigma X (gamma.inv.app X t)) := rfl

/-- Derived action is continuous, not postulated as a source group interface. -/
theorem genericAction_continuous (gamma : GeometricPath h27 D w htwo hw z j S) :
    Continuous (genericAction h27 D w htwo hw z j S gamma) :=
  (pathTransport_continuous h27 D w htwo hw z j S gamma).comp
    (evaluationAction_continuous h27 D w htwo hw z j S)

/-- EXACT existing comparison from this same native generic fiber functor. -/
def nativeComparison : FibreAut (genericFibre h27 D w) →* PiEtale h27 D w :=
  (localCurve h27 D w).temperedPresentation.2.1

/-- This comparison's continuity is the existing original theorem, not a new input. -/
theorem nativeComparison_continuous : Continuous (nativeComparison h27 D w) :=
  (localCurve h27 D w).temperedPresentation.2.2

/-- Actual etale decomposition homomorphism determined by original residue and path.
It is not yet labeled an ArithmeticProjection section without constant-cover comparison. -/
def etaleDecomposition (gamma : GeometricPath h27 D w htwo hw z j S) :
    GK h27 D w →* PiEtale h27 D w :=
  (nativeComparison h27 D w).comp (genericAction h27 D w htwo hw z j S gamma)

/-- Continuity through the genuine original comparison. -/
theorem etaleDecomposition_continuous (gamma : GeometricPath h27 D w htwo hw z j S) :
    Continuous (etaleDecomposition h27 D w htwo hw z j S gamma) :=
  (nativeComparison_continuous h27 D w).comp
    (genericAction_continuous h27 D w htwo hw z j S gamma)

/-- The same point action passes through the ACTUAL native comparison, literally. -/
theorem etaleDecomposition_eq (gamma : GeometricPath h27 D w htwo hw z j S)
    (sigma : GK h27 D w) :
    etaleDecomposition h27 D w htwo hw z j S gamma sigma =
      (localCurve h27 D w).temperedPresentation.2.1
        (genericAction h27 D w htwo hw z j S gamma sigma) := rfl

end Iut.SourceFaithful.ActualOriginalThetaResiduePaths
