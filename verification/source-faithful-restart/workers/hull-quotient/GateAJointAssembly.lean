import GateAPointContainment
import ActualOriginalThetaJointPacket

/-!
# Assembling `JointNativeAt` from the constructed Gate A premises (conditional on `E`, `hJoint`)

At every ORIGINAL bad place `w` and root choice `z`, the following premises of the unchanged
`ActualOriginalThetaJointPacket.JointNativeAt` are CONSTRUCTED (no assumed fields):

* `A` = `ActualConstructedArithmeticProjection.projection` (the constructed arithmetic projection);
* `C` = `GateAGraphCharacter.graphCharacter` (deck character of the Tate `ℤ`-cover on `Π_X`);
* `H` = `GateADoubleOriginal.doubledH` (`Π_Ÿ` of the doubled cover, `[Π_Y : H] ≤ 2`);
* `tau` = the existing scalar `fourthRootUnit` (`τ² = −1` in `K_v`);
* `S0`, `S i` = the ORIGINAL constructed residues `originalPointResidue … j`;
* `gamma0`, `gamma i` = the marked paths `GateAPointLift.markedGamma … j`;
* `P0`, `P i` = `GateAPointContainment.doubledPointLift … j` (DERIVED containment in `H`).

The two remaining premises are kept as explicit hypotheses of `jointNativeAt_of`:
`E : CompatibleCoverEtaSystem A C H` (the all-`N` action difference on `H`) and
`hJoint` (the native theta evaluation at each positive label for that `E` and these data).
-/

noncomputable section

namespace Iut.SourceFaithful.GateAJointAssembly

open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaCoverEta
open ActualInitialThetaGaussianPilot ActualThetaNativeEvaluationBinding
open ActualOriginalThetaQEvaluationPoints ActualOriginalThetaQEvaluationAnalytic
open ActualOriginalThetaResidueConstruction
open GateAGraphCharacter GateADoubleOriginal GateAPointLift GateAPointContainment

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
  (z : rootFiber D htwo (D.V.sectFin w))

/-- Constructed premise `A`. -/
abbrev projA : ArithmeticProjection h27 D w :=
  ActualConstructedArithmeticProjection.projection h27 D w htwo hw

/-- Constructed premise `tau` (the scalar fourth root of unity of `JointNativeAt`). -/
def tauScalar : {a : (K h27 D w)ˣ // a ^ 2 = -1} :=
  ⟨fourthRootUnit h27 D w, fourthRootUnit_sq h27 D w⟩

/-- **`JointNativeAt` from the constructed premises, given only `E` and `hJoint`.** -/
def jointNativeAt_of
    (E : CompatibleCoverEtaSystem h27 D w (projA h27 D htwo w hw)
      (graphCharacter h27 D htwo w hw z) (doubledH h27 D htwo w hw z))
    (hJoint : ∀ i : GaussianLabel D,
      HasNativeThetaEvaluationAt h27 D w (projA h27 D htwo w hw)
        (graphCharacter h27 D htwo w hw z) (doubledH h27 D htwo w hw z) htwo hw z (i.val + 1)
        (originalPointResidue h27 D w htwo hw z (i.val + 1))
        (markedGamma h27 D w htwo hw z (i.val + 1))
        (doubledPointLift h27 D w htwo hw z (i.val + 1))
        (originalPointResidue h27 D w htwo hw z 0) (markedGamma h27 D w htwo hw z 0)
        (doubledPointLift h27 D w htwo hw z 0) E
        (tauScalar h27 D w).val (tauScalar h27 D w).property) :
    ActualOriginalThetaJointPacket.JointNativeAt h27 D htwo w hw z :=
  ⟨projA h27 D htwo w hw, graphCharacter h27 D htwo w hw z, doubledH h27 D htwo w hw z, E,
    tauScalar h27 D w, originalPointResidue h27 D w htwo hw z 0, markedGamma h27 D w htwo hw z 0,
    doubledPointLift h27 D w htwo hw z 0,
    fun i => originalPointResidue h27 D w htwo hw z (i.val + 1),
    fun i => markedGamma h27 D w htwo hw z (i.val + 1),
    ⟨fun i => doubledPointLift h27 D w htwo hw z (i.val + 1), hJoint⟩⟩

/-- The existing consumer `branches_exist` applied to the assembled packet. -/
theorem branches_exist_of (hb : Iut.IsBadK D (D.V.sectFin w))
    (E : CompatibleCoverEtaSystem h27 D w (projA h27 D htwo w hw)
      (graphCharacter h27 D htwo w hw z) (doubledH h27 D htwo w hw z))
    (hJoint : ∀ i : GaussianLabel D,
      HasNativeThetaEvaluationAt h27 D w (projA h27 D htwo w hw)
        (graphCharacter h27 D htwo w hw z) (doubledH h27 D htwo w hw z) htwo hw z (i.val + 1)
        (originalPointResidue h27 D w htwo hw z (i.val + 1))
        (markedGamma h27 D w htwo hw z (i.val + 1))
        (doubledPointLift h27 D w htwo hw z (i.val + 1))
        (originalPointResidue h27 D w htwo hw z 0) (markedGamma h27 D w htwo hw z 0)
        (doubledPointLift h27 D w htwo hw z 0) E
        (tauScalar h27 D w).val (tauScalar h27 D w).property) :
    ∃ b, ActualOriginalThetaJointPacket.Marks h27 D htwo w hw z
      (jointNativeAt_of h27 D htwo w hw z E hJoint) b :=
  ActualOriginalThetaJointPacket.branches_exist h27 D htwo w hw hb z _

end Iut.SourceFaithful.GateAJointAssembly

#print axioms Iut.SourceFaithful.GateAJointAssembly.jointNativeAt_of
#print axioms Iut.SourceFaithful.GateAJointAssembly.branches_exist_of
