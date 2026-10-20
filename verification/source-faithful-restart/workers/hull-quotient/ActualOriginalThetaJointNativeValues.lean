import SourceThetaDataCarrier
import ActualThetaNativeEvaluationBinding
import ActualInitialThetaNativeValueProfile

/-!
# Joint original native evaluation -> actual full Gaussian branch family

This is the bounded all-label APPLICATION of an exact
accepted earlier JOINT EtTh/IUTII native evaluation input. ONE original
H/root-eta environment, native q root, fourth-root unit and zero-label
residue/path/lift are shared. Every actual positive-label residue, full
finite-etale fiber path and original H lift remains in the conclusion's
allN Kummer class predicate. No independent anonymous GK sections occur.

The earlier canonical joint witness (including its original doubled-cover,
Tate branch and conjugate-synchronization identification) is NOT constructed
or inferred from this conditional theorem. At each label it preserves the
actual full mu_(2ell) branch and SAME value shared by ALL N. The equality
is inside the SAME holomorphic structure, not a Theta-link, all-integer
Ind3/SHE comparison, E1 upper bound, or E2 epsilon lower approach.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaJointNativeValues
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaCoverEta
open ActualInitialThetaGaussianPilot ActualThetaNativeEvaluationBinding
open ActualOriginalThetaQEvaluationPoints ActualOriginalThetaQEvaluationAnalytic
open ActualOriginalThetaResidueLocal ActualOriginalThetaResiduePaths
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)
variable (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
variable (H : Subgroup (PiY h27 D w C))
variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (hb : Iut.IsBadK D (D.V.sectFin w))
variable (z : rootFiber D htwo (D.V.sectFin w))

include hb

/-- The same original native environment yields ONE joint actual branch family.
`hJoint` is the exact earlier native JOINT premise, not an instantiated source
witness and not a later comparison claim. All geometric input labels survive. -/
theorem native_joint_branch_family
    (E : CompatibleCoverEtaSystem h27 D w A C H)
    (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)
    (S0 : OriginalPointResidue h27 D w htwo hw z 0)
    (gamma0 : GeometricPath h27 D w htwo hw z 0 S0)
    (P0 : NativeCoverPointLift h27 D w A C H htwo hw z 0 S0 gamma0)
    (S : ∀ i : GaussianLabel D, OriginalPointResidue h27 D w htwo hw z (i.val+1))
    (gamma : ∀ i : GaussianLabel D, GeometricPath h27 D w htwo hw z (i.val+1) (S i))
    (P : ∀ i : GaussianLabel D, NativeCoverPointLift h27 D w A C H htwo hw z (i.val+1)
      (S i) (gamma i))
    (hJoint : ∀ i : GaussianLabel D, HasNativeThetaEvaluationAt h27 D w A C H htwo hw z
      (i.val+1) (S i) (gamma i) (P i) S0 gamma0 P0 E tau htau) :
    ∃ b : GaussianLabel D → rootsOfUnity (2*D.ℓ) (K h27 D w),
      ∀ i : GaussianLabel D,
        (b i).val * z.val ^ ((i.val+1)^2) ∈
          standardInverseEllValues h27 D htwo w hw z tau (i.val+1) ∧
        IsRelativeNativeKummerValueAt h27 D w A C H htwo hw z (i.val+1)
          (S i) (gamma i) (P i) S0 gamma0 P0 E
          ((b i).val * z.val ^ ((i.val+1)^2)) := by
  classical
  have hx : ∀ i : GaussianLabel D, ∃ a : (K h27 D w)ˣ,
      a ∈ standardInverseEllValues h27 D htwo w hw z tau (i.val+1) ∧
      IsRelativeNativeKummerValueAt h27 D w A C H htwo hw z (i.val+1)
        (S i) (gamma i) (P i) S0 gamma0 P0 E a := hJoint
  choose a ha hKummer using hx
  let b : GaussianLabel D → rootsOfUnity (2*D.ℓ) (K h27 D w) := fun i =>
    ⟨a i / z.val ^ ((i.val+1)^2),(mem_rootsOfUnity _ _).mpr
      ((standard_value_iff h27 D htwo w hw hb z tau htau (i.val+1) (a i)).mp (ha i))⟩
  have hvalue : ∀ i : GaussianLabel D, (b i).val * z.val ^ ((i.val+1)^2) = a i := by
    intro i
    exact div_mul_cancel _ _
  refine ⟨b,fun i => ?_⟩
  rw [hvalue i]
  exact ⟨ha i,hKummer i⟩

end Iut.SourceFaithful.ActualOriginalThetaJointNativeValues

-- Exhaustive scoped named declaration audit.
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualOriginalThetaJointNativeValues.native_joint_branch_family
