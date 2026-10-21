import ActualOriginalThetaJointPacket
import LocalSourceBindingIntegralEvaluation

/-!
# Gate D integration: consume Gate A's one original joint native witness

The endpoint conclusion retains the literal C,H,E and marked positive/zero
points of the SAME input. This theorem constructs no canonical JointNativeAt;
Gate A must produce that input. It introduces no fresh hEval/source-identity
premise and no all-log membership, inequality or comparison bound.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.GateCDJointEndpoint
open NumberField CategoryTheory Iut.Anabelian Iut.Frobenioid
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaCoverEta
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualInitialThetaWeightedDeterminant
open ActualThetaNativeEvaluationBinding ActualOriginalThetaQEvaluationPoints
open ActualOriginalThetaResidueLocal ActualOriginalThetaResiduePaths
open ActualOriginalQDeterminantStructure ActualOriginalQDeterminantNative
open ActualOriginalQDeterminantRoots ActualOriginalQDeterminantLocalization
open ActualOriginalQDeterminantTensorTwist ActualGaloisMuFrobenioid
open ActualOriginalThetaJointPacket LocalSourceBindingIntegralEvaluation

/-- The first POSITIVE original Gaussian label (j=1), not the zero point. -/
def firstLabel (D : Iut.InitialThetaData.{u}) : GaussianLabel D := ⟨0, by
  have h := D.prime.five_le
  change 5 ≤ D.ℓ at h
  omega⟩

variable (D : Iut.InitialThetaData.{u}) (p : Nat.Primes)
  (htwo : Iut.TwoTorsionRational D) (w : ModFiber D p)
  (h27 : AffOrbicurve.CanLift27.{u}) (hw : w.val ∈ D.VBad)
  (z : rootFiber D htwo (D.V.sectFin w.val))

/-- Exact marked q conclusion with Gate A's original joint source retained. -/
def EndpointFor (J : JointNativeAt h27 D htwo w.val hw z)
    (q : rootFiber D htwo (D.V.sectFin w.val)) : Prop :=
  match J with
  | ⟨A,C,H,E,tau,S0,gamma0,P0,S,gamma,P⟩ =>
    IsRelativeNativeKummerValueAt h27 D w.val A C H htwo hw z 1
        (S (firstLabel D)) (gamma (firstLabel D)) (P.val (firstLabel D))
        S0 gamma0 P0 E q.val ∧
      (∀ B : Base D p w,
        muMap (Functions D p w) B (qSection D p htwo w q B) =
          muMap (Functions D p w) B (qSection D p htwo w z B)) ∧
      qLine D p htwo w q = qLine D p htwo w z ∧
      (∀ (i : GaussianLabel D) (t : Tail D p i),
        qTensorLattice D p htwo i w t q = qTensorLattice D p htwo i w t z) ∧
      (∀ i j : GaussianLabel D,
        determinantIdeal D p htwo i w q = determinantIdeal D p htwo j w z) ∧
      (∀ (i j : GaussianLabel D) (Y : RootStages D p htwo i w q)
          (Z : RootStages D p htwo j w z),
        globalCoordinate D p htwo i w q Y = globalCoordinate D p htwo j w z Z ∧
          arithmeticComponent D p htwo i w q Y = arithmeticComponent D p htwo j w z Z)

/-- Gate A's joint native output supplies the exact original marked q endpoint.
This is conditional integration, not an existence theorem for the source. -/
theorem jointNativeAt_endpoint
    (hb : Iut.IsBadK D (D.V.sectFin w.val))
    (J : JointNativeAt h27 D htwo w.val hw z) :
    ∃ q, EndpointFor D p htwo w h27 hw z J q := by
  rcases J with ⟨A,C,H,E,⟨tau,htau⟩,S0,gamma0,P0,S,gamma,⟨P,hJoint⟩⟩
  exact firstEvaluation_fixed_integral_q_endpoint D p htwo w h27 A C H hw hb z
    (S (firstLabel D)) (gamma (firstLabel D)) (P (firstLabel D))
    S0 gamma0 P0 E tau htau (hJoint (firstLabel D))

end Iut.SourceFaithful.GateCDJointEndpoint
#print axioms Iut.SourceFaithful.GateCDJointEndpoint.firstLabel
#print axioms Iut.SourceFaithful.GateCDJointEndpoint.EndpointFor
#print axioms Iut.SourceFaithful.GateCDJointEndpoint.jointNativeAt_endpoint
