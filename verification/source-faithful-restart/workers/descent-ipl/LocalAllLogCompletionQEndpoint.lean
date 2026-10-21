import LocalAllLogCompletionNormalization
import ActualOriginalQDeterminantLocalization

/-!
# Applying the original completion-degree formula to the selected q endpoint

These two consumers discharge only the ordinary completion-degree premise of
`ActualOriginalQDeterminantLocalization`. Every original place, selected place,
root, root-stage datum, scalar action, tensor map, and source component is kept.
In particular, this does not identify the theta/U output with the q endpoint,
construct a source Kummer diagram, or prove Corollary 3.12.

DRAFT: not yet checked; this module and its completion-degree dependencies must
pass the root's serialized compiler queue before a checked result is claimed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

namespace Iut.SourceFaithful.LocalAllLogCompletionQEndpoint

open NumberField Iut.Frobenioid Iut.LocalConstruct
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualInitialThetaWeightedPower (selectedDegree)
open ActualInitialThetaWeightedDeterminant (NativeField localField)
open ActualOriginalQDeterminantStructure ActualOriginalQDeterminantNative
open ActualOriginalQDeterminantRoots ActualSourceCommonRootNormalization
open ActualOriginalQDeterminantLocalization
open ActualNativeLocalization ActualCompletionTower
open Frobenioid.ArithLineBundle'
open Iut.Arakelov
open LocalAllLogCompletionNormalization

variable (D : Iut.InitialThetaData.{u}) (p : Nat.Primes)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (w : ModFiber D p) (z : rootFiber D htwo (D.V.sectFin w.val))

local instance basePrime : Fact (residueChar w.val = p) := ⟨w.property⟩
local instance nativePrime : Fact (residueChar (D.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver w.val)).trans w.property⟩
local instance nativeLiesOver : Fact (FinitePlace.LiesOver (D.V.sectFin w.val) w.val) :=
  ⟨D.V.sectFin_liesOver w.val⟩

/-- The signed original q component is the original source `-r_v`, using the
derived degree formula for the same completion with its original Qp action. -/
theorem arithmeticComponent_sourceR
    (hw : Iut.IsBadK D (D.V.sectFin w.val))
    (Y : RootStages D p htwo i w z) :
    arithmeticComponent D p htwo i w z Y = -sourceR D p htwo w z hw :=
  ActualOriginalQDeterminantLocalization.arithmeticComponent_sourceR D p htwo i w z
    (finiteCompletionDegreeFormula D) hw Y

-- These are precisely the module structures used by the original tensor map.
local instance packetIntegerModule (t : ActualInitialThetaWeightedDeterminant.Tail D p i) :
    Module (NativeIntegers D p w) (ActualInitialThetaWeightedDeterminant.Block D p i w t) :=
  (ActualSelectedFactorStructure.selectedIntegerAlgebra p
    (places D p i (ActualInitialThetaWeightedDeterminant.tuple D p i w t))
    (ActualInitialThetaGaussianHull.zeroLabel D i)).toModule

local instance structureIntegerModule (t : ActualInitialThetaWeightedDeterminant.Tail D p i) :
    Module (NativeIntegers D p w) (structureLattice D p i w t) :=
  Submodule.module (structureLattice D p i w t)

local instance qLineIntegerModule :
    Module (NativeIntegers D p w) (ActualOriginalQDeterminantTensorTwist.qLine D p htwo w z) :=
  Submodule.module (ActualOriginalQDeterminantTensorTwist.qLine D p htwo w z)

set_option synthInstance.maxHeartbeats 100000 in
/-- The literal selected-place q tensor, root-mark, and unchanged-rho endpoint,
with its ordinary completion-degree input discharged. The source root stages
and bad-place witness remain the exact inputs of the original theorem. -/
theorem original_q_endpoint
    (hw : Iut.IsBadK D (D.V.sectFin w.val))
    (Y : RootStages D p htwo i w z) :
    (∀ t : ActualInitialThetaWeightedDeterminant.Tail D p i,
      LinearMap.range (ActualOriginalQDeterminantTensorTwist.twistMap D p htwo i w t z) =
        qTensorLattice D p htwo i w t z) ∧
    (processionM D • ActualQFrobenioidMarking.rootFunction Y =
      -(exponent D p i w • qSection D p htwo w z (ActualQFrobenioidMarking.rootOrbit Y))) ∧
    (nativeScale w.val (D.V.sectFin w.val) * globalCoordinate D p htwo i w z Y =
      (ActualQFrobenioidMarking.rootDivisor Y : ℝ)) ∧
    arithmeticComponent D p htwo i w z Y = -sourceR D p htwo w z hw :=
  ActualOriginalQDeterminantLocalization.original_q_endpoint D p htwo i w z
    (finiteCompletionDegreeFormula D) hw Y

end Iut.SourceFaithful.LocalAllLogCompletionQEndpoint

#print axioms Iut.SourceFaithful.LocalAllLogCompletionQEndpoint.arithmeticComponent_sourceR
#print axioms Iut.SourceFaithful.LocalAllLogCompletionQEndpoint.original_q_endpoint
