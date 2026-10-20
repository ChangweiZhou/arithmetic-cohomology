import SourceThetaDataCarrier
import ActualOriginalThetaQEvaluationIntegral
import ActualOriginalQDeterminantLocalization

/-!
# Actual first normalized analytic theta value to the original marked q endpoint

The input fiber is defined by the ACTUAL signed theta series, its original
period lift and standard integral sign. Its original q-root mark is DERIVED.
This consumer does not identify that analytic fiber with the canonical EtTh
section-pair restriction: the genuine original residue/eta binder is still missing.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaQEvaluationEndpoint
open NumberField Iut.Anabelian Iut.Frobenioid Iut.LocalConstruct
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints ActualOriginalThetaQEvaluationAnalytic
open ActualOriginalQDeterminantStructure ActualOriginalQDeterminantNative
open ActualOriginalQDeterminantRoots ActualOriginalQDeterminantLocalization
open ActualSourceCommonRootNormalization
attribute [local instance low] Classical.propDecidable
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
variable (hb : Iut.IsBadK D (D.V.sectFin w))

/-- The ACTUAL original covering has degree ell; the point calculation uses this map. -/
theorem original_cover_degree : D.orb.XKu_to_XK.n = D.ℓ := by
  have h := D.orb.XKu_to_XK.mul
  change D.orb.XKu_to_XK.n * 1 = D.orb.XKu.level at h
  rw [mul_one] at h
  exact h.trans D.orb.XKu_type.2.1

include hb in
/-- Same native cover, same original noncuspidal evaluation point, same mu-minus image. -/
theorem original_cover_evaluation (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ) :
    (Orbicurve.Cover.baseChange
      (FinitePlace.embedding (D.V.sectFin w).maximalIdeal) D.orb.XKu_to_XK).n •
      evaluationPoint h27 D htwo w hw z j = muMinus h27 D w hw := by
  change D.orb.XKu_to_XK.n • evaluationPoint h27 D htwo w hw z j = _
  rw [original_cover_degree]
  exact evaluationPoint_over_muMinus h27 D htwo w hw hb z j

/-- Original prime over which the actual point and determinant live. -/
abbrev p := ActualNonarchPrimeStrip.prime D w
/-- SAME original base place in the true rational-prime fiber. -/
def modPlace : ActualInitialThetaSourcePacket.ModFiber D (p h27 D w) :=
  ⟨w,(ActualNonarchPrimeStrip.prime_eq_base D w).symm⟩

local instance nativePrime : Fact (residueChar (D.V.sectFin w) = p h27 D w) := ⟨rfl⟩
local instance basePrime : Fact (residueChar w = p h27 D w) :=
  ⟨(ActualNonarchPrimeStrip.prime_eq_base D w).symm⟩
local instance nativeLiesOver : Fact (FinitePlace.LiesOver (D.V.sectFin w) w) :=
  ⟨D.V.sectFin_liesOver w⟩

/-- Actual normalized first theta value, now carrying its DERIVED original q-root mark. -/
def firstRoot (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)
    (a : (K h27 D w)ˣ)
    (ha : a ∈ standardInverseEllValues h27 D htwo w hw z tau 1) :
    rootFiber D htwo (D.V.sectFin w) :=
  ⟨a,first_value_rootFiber h27 D htwo w hw hb z tau htau a ha⟩

/-- The section is the original marked q generator, with its own-stage mu origin retained. -/
theorem firstRoot_section (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) (a : (K h27 D w)ˣ)
    (ha : a ∈ standardInverseEllValues h27 D htwo w hw z tau 1)
    (A : Base D (p h27 D w) (modPlace h27 D w)) :
    qSection D (p h27 D w) htwo (modPlace h27 D w)
      (firstRoot h27 D htwo w hw hb z tau htau a ha) A =
    ActualQFrobenioidMarking.baseFunction A
      (Units.map (ActualLocalFieldRealization.completionImageEquiv (p h27 D w)
        (D.V.sectFin w)).toMonoidHom a) := rfl

local notation "NF" =>
  ActualInitialThetaWeightedDeterminant.NativeField D (p h27 D w) (modPlace h27 D w)
local instance originalPadic : Algebra ℚ_[p h27 D w] NF :=
  padicAlgebra (nativePrime h27 D w).out
local instance originalInteger : Algebra ℤ_[p h27 D w] NF :=
  ((algebraMap ℚ_[p h27 D w] NF).comp
    (algebraMap ℤ_[p h27 D w] ℚ_[p h27 D w])).toAlgebra
local instance originalTower : IsScalarTower ℤ_[p h27 D w] ℚ_[p h27 D w] NF :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

local instance originalBlockIntegers (i : GaussianLabel D)
    (t : ActualInitialThetaWeightedDeterminant.Tail D (p h27 D w) i) :
    Algebra (integralClosure ℤ_[p h27 D w]
      (ActualInitialThetaWeightedDeterminant.NativeField D (p h27 D w) (modPlace h27 D w)))
      (ActualInitialThetaWeightedDeterminant.Block D (p h27 D w) i (modPlace h27 D w) t) :=
  ActualSelectedFactorStructure.selectedIntegerAlgebra (p h27 D w)
    (ActualInitialThetaSourcePacket.places D (p h27 D w) i
      (ActualInitialThetaWeightedDeterminant.tuple D (p h27 D w) i (modPlace h27 D w) t))
    (ActualInitialThetaGaussianHull.zeroLabel D i)

set_option synthInstance.maxHeartbeats 100000 in
-- Retain the literal original integral-lattice tensor; elaborate its nested scalar towers.
/-- Original O-twisted tensor determinant, original q marking, unchanged rho,
and signed source component for EVERY actual formal M-root of the analytic value. -/
theorem original_theta_q_endpoint (i : GaussianLabel D)
    (z : rootFiber D htwo (D.V.sectFin w))
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) (a : (K h27 D w)ˣ)
    (ha : a ∈ standardInverseEllValues h27 D htwo w hw z tau 1)
    (hdegree : ActualSourceCommonNormalization.Conditional.FiniteCompletionDegreeFormula D)
    (Y : RootStages D (p h27 D w) htwo i (modPlace h27 D w)
      (firstRoot h27 D htwo w hw hb z tau htau a ha)) :
    ‖rawTheta h27 D w hw tau‖ = 1 ∧
    (∀ t : ActualInitialThetaWeightedDeterminant.Tail D (p h27 D w) i,
      LinearMap.range (ActualOriginalQDeterminantTensorTwist.twistMap D (p h27 D w)
        htwo i (modPlace h27 D w) t (firstRoot h27 D htwo w hw hb z tau htau a ha)) =
        qTensorLattice D (p h27 D w) htwo i (modPlace h27 D w) t
          (firstRoot h27 D htwo w hw hb z tau htau a ha)) ∧
    (processionM D • ActualQFrobenioidMarking.rootFunction Y =
      -(exponent D (p h27 D w) i (modPlace h27 D w) •
        qSection D (p h27 D w) htwo (modPlace h27 D w)
          (firstRoot h27 D htwo w hw hb z tau htau a ha)
          (ActualQFrobenioidMarking.rootOrbit Y))) ∧
    (ActualNativeLocalization.nativeScale w (D.V.sectFin w) *
        globalCoordinate D (p h27 D w) htwo i (modPlace h27 D w)
          (firstRoot h27 D htwo w hw hb z tau htau a ha) Y =
      (ActualQFrobenioidMarking.rootDivisor Y : ℝ)) ∧
    arithmeticComponent D (p h27 D w) htwo i (modPlace h27 D w)
        (firstRoot h27 D htwo w hw hb z tau htau a ha) Y =
      -sourceR D (p h27 D w) htwo (modPlace h27 D w)
        (firstRoot h27 D htwo w hw hb z tau htau a ha) hb :=
  ⟨ActualOriginalThetaQEvaluationIntegral.raw_normalizer_norm_one h27 D w hw hb tau htau,
    original_q_endpoint D (p h27 D w) htwo i (modPlace h27 D w)
      (firstRoot h27 D htwo w hw hb z tau htau a ha) hdegree hb Y⟩

end Iut.SourceFaithful.ActualOriginalThetaQEvaluationEndpoint
