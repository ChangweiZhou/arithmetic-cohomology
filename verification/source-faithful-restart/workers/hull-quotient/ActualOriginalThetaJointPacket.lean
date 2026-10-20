import SourceThetaDataCarrier
import ActualOriginalThetaJointNativeValues
import ActualInitialThetaNativeProfileInd1

/-!
# Conditional original joint native values in the SAME full tensor family

This is only the arithmetic CONSUMER of supplied earlier joint local
EtTh/IUTII inputs. Actual original H/eta/root/tau/zero-label residue-path-lift
and all positive labels remain together at each actual bad place. The
canonical earlier witness and its simultaneous global source identification
are NOT supplied by this container or by its application.

The SAME root by actual place and native branch by(label,place) enter all
original tensor summands, BEFORE additive Ind2 and the full categorical
procession. At unmarked good places an explicitly supplied actual native
branch is retained; no source equality at those places is inferred. The
conclusion is membership in the actual arithmetic least hulls already
constructed. It is not an identification with whole all-log/Ind3 U, a
horizontal Theta-link, E1, or E2.
-/
open scoped Pointwise
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaJointPacket
open NumberField Iut.Anabelian Iut.LocalConstruct
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaCoverEta
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualThetaNativeEvaluationBinding ActualOriginalThetaQEvaluationPoints
open ActualOriginalThetaQEvaluationAnalytic ActualOriginalThetaResidueLocal
open ActualOriginalThetaResiduePaths ActualInitialThetaNativeValueProfile
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (htwo : Iut.TwoTorsionRational D)

/-- Standard dependent packaging of the already typed exact earlier LOCAL
joint input. No inhabitant or canonical source identity is asserted. -/
abbrev JointNativeAt (w : Index h27 D) (hw : w ∈ D.VBad)
    (z : rootFiber D htwo (D.V.sectFin w)) :=
  Σ A : ArithmeticProjection h27 D w,
  Σ C : GraphCharacter h27 D w,
  Σ H : Subgroup (PiY h27 D w C),
  Σ E : CompatibleCoverEtaSystem h27 D w A C H,
  Σ tau : {a : (K h27 D w)ˣ // a ^ 2 = -1},
  Σ S0 : OriginalPointResidue h27 D w htwo hw z 0,
  Σ gamma0 : GeometricPath h27 D w htwo hw z 0 S0,
  Σ P0 : NativeCoverPointLift h27 D w A C H htwo hw z 0 S0 gamma0,
  Σ S : (∀ i : GaussianLabel D, OriginalPointResidue h27 D w htwo hw z (i.val+1)),
  Σ gamma : (∀ i : GaussianLabel D, GeometricPath h27 D w htwo hw z (i.val+1) (S i)),
  {P : (∀ i : GaussianLabel D, NativeCoverPointLift h27 D w A C H htwo hw z (i.val+1)
    (S i) (gamma i)) //
  ∀ i : GaussianLabel D, HasNativeThetaEvaluationAt h27 D w A C H htwo hw z
    (i.val+1) (S i) (gamma i) (P i) S0 gamma0 P0 E tau.val tau.property}


/-- The exact local markings, with ONE value shared by all positive N. -/
def Marks (w : Index h27 D) (hw : w ∈ D.VBad)
    (z : rootFiber D htwo (D.V.sectFin w))
    (J : JointNativeAt h27 D htwo w hw z)
    (b : GaussianLabel D → rootsOfUnity (2 * D.ℓ) (K h27 D w)) : Prop :=
  match J with
  | ⟨A,C,H,E,tau,S0,gamma0,P0,S,gamma,P⟩ =>
    ∀ i : GaussianLabel D,
      (b i).val * z.val ^ ((i.val+1)^2) ∈
        standardInverseEllValues h27 D htwo w hw z tau.val (i.val+1) ∧
      IsRelativeNativeKummerValueAt h27 D w A C H htwo hw z (i.val+1)
        (S i) (gamma i) (P.val i) S0 gamma0 P0 E
        ((b i).val * z.val ^ ((i.val+1)^2))

/-- Exact earlier joint input has an actual joint local branch family.
This is a derived consumer, not an existence theorem for that earlier input. -/
theorem branches_exist (w : Index h27 D) (hw : w ∈ D.VBad)
    (hb : Iut.IsBadK D (D.V.sectFin w))
    (z : rootFiber D htwo (D.V.sectFin w))
    (J : JointNativeAt h27 D htwo w hw z) :
    ∃ b, Marks h27 D htwo w hw z J b := by
  rcases J with ⟨A,C,H,E,⟨tau,htau⟩,S0,gamma0,P0,S,gamma,⟨P,hJoint⟩⟩
  exact ActualOriginalThetaJointNativeValues.native_joint_branch_family h27 D w A C H
    htwo hw hb z E tau htau S0 gamma0 P0 S gamma P hJoint

/-- Actual full branch family selected only from the preceding proved local result. -/
def localBranches (w : Index h27 D) (hw : w ∈ D.VBad)
    (hb : Iut.IsBadK D (D.V.sectFin w))
    (z : rootFiber D htwo (D.V.sectFin w))
    (J : JointNativeAt h27 D htwo w hw z) :=
  Classical.choose (branches_exist h27 D htwo w hw hb z J)

/-- All actual residue/path/lift/allN labels survive selection. -/
theorem localBranches_marks (w : Index h27 D) (hw : w ∈ D.VBad)
    (hb : Iut.IsBadK D (D.V.sectFin w))
    (z : rootFiber D htwo (D.V.sectFin w))
    (J : JointNativeAt h27 D htwo w hw z) :
    Marks h27 D htwo w hw z J (localBranches h27 D htwo w hw hb z J) :=
  Classical.choose_spec (branches_exist h27 D htwo w hw hb z J)

variable (p : Nat.Primes)

/-- The original actual bad-place subset of the source place fiber. -/
abbrev BadFiber := {w : ModFiber D p // w.val ∈ D.VBad}

variable (r : RootChoices D p htwo)
variable (hb : ∀ w : BadFiber h27 D p, Iut.IsBadK D (D.V.sectFin w.val.val))
variable (J : ∀ w : BadFiber h27 D p,
  JointNativeAt h27 D htwo w.val.val w.property (r w.val))

/-- ONE actual native branch by(label,place), shared across EVERY summand.
Good-place branches are explicit original arithmetic input, not inferred source values. -/
def packetBranches (bGood : BranchChoices D p) : BranchChoices D p := by
  classical
  exact fun i w => if hw : w.val ∈ D.VBad then
    localBranches h27 D htwo w.val hw (hb ⟨w,hw⟩) (r w) (J ⟨w,hw⟩) i
    else bGood i w

/-- The SAME local native marks are retained in the global actual packet coefficient. -/
theorem packetBranches_marks (bGood : BranchChoices D p) (w : BadFiber h27 D p) :
    Marks h27 D htwo w.val.val w.property (r w.val) (J w)
      (fun i => packetBranches h27 D htwo p r hb J bGood i w.val) := by
  classical
  simpa only [packetBranches,dif_pos w.property] using
    localBranches_marks h27 D htwo w.val.val w.property (hb w) (r w.val) (J w)

/-- Direct application to the ORIGINAL correlated whole tensor packet, then
all additive Ind2 and ALL original procession choices. No comparison input. -/
theorem packet_images_mem_full_hull
    (logs : ∀ q : Nat.Primes, ActualTautologicalLogFrobenioid.NativeLogarithm q)
    (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs)
    (bGood : BranchChoices D p) (i : GaussianLabel D)
    (e : Isometries D p (logs p) i) (x : Packet D p i)
    (hx : x ∈ shell D p (logs p) i)
    (F : ActualInitialThetaNativeProfileInd1.Choices D logs)
    (t : SourceTuple D p i) :
    (ActualInitialThetaInd1Binding.action D logs F p i
      (ActualInitialThetaSourcePacket.action D p (logs p) i e
        (profileSection D p htwo r (packetBranches h27 D htwo p r hb J bGood) i * x))) t ∈
      (ActualInitialThetaNativeProfileInd1.hullUnit D logs p htwo i R t).val •
        integral p (ActualSourceDeterminantWeights.packetPlaces p (chosen D p i) t) := by
  apply ActualInitialThetaNativeProfileInd1.component_subset_hull D logs p htwo i R t
  refine ⟨_,?_,rfl⟩
  apply ActualInitialThetaNativeProfileInd1.action_mem D logs p htwo i F
  exact ⟨r,packetBranches h27 D htwo p r hb J bGood,e,x,hx,rfl⟩

end Iut.SourceFaithful.ActualOriginalThetaJointPacket

-- Exhaustive scoped named declaration audit.
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualOriginalThetaJointPacket.JointNativeAt
#print axioms Iut.SourceFaithful.ActualOriginalThetaJointPacket.Marks
#print axioms Iut.SourceFaithful.ActualOriginalThetaJointPacket.branches_exist
#print axioms Iut.SourceFaithful.ActualOriginalThetaJointPacket.localBranches
#print axioms Iut.SourceFaithful.ActualOriginalThetaJointPacket.localBranches_marks
#print axioms Iut.SourceFaithful.ActualOriginalThetaJointPacket.BadFiber
#print axioms Iut.SourceFaithful.ActualOriginalThetaJointPacket.packetBranches
#print axioms Iut.SourceFaithful.ActualOriginalThetaJointPacket.packetBranches_marks
#print axioms Iut.SourceFaithful.ActualOriginalThetaJointPacket.packet_images_mem_full_hull
