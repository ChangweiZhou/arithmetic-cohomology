import GateASourceLineTwistPullback
import Iut.SourceFaithful.Algebra.PullbackTwistFrameKernel

/-! SOURCE ONLY thin adapter to the generic Oka/Mathlib frame kernel.
The accepted source comparison is not redefined; the generic theorem is
specialized to its exact definitions and then to the original source maps. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.GateASourceLinePullbackFrame
open GateASourceLineTwistPullback
abbrev unitTwistToPushforward := @Iut.SourceFaithful.PullbackTwistFrameKernel.unitTwistToPushforward.{u}
abbrev canonicalPullbackLineHom := @Iut.SourceFaithful.PullbackTwistFrameKernel.canonicalPullbackLineHom.{u}
abbrev unitTwistToPushforward_frame := @Iut.SourceFaithful.PullbackTwistFrameKernel.unitTwistToPushforward_frame.{u}
abbrev canonicalPullbackLineHom_adjoint := @Iut.SourceFaithful.PullbackTwistFrameKernel.canonicalPullbackLineHom_adjoint.{u}

variable {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X)
  {ι : Type} {U : ι → Opens X} (c : ModCocycle U)

/-- The source's ALREADY ACCEPTED comparison has the kernel's canonical
frame map; the generic definitions are definitionally the same. -/
theorem sourcePullbackUnitComparison_hom_eq (hU : ⨆ i, U i = ⊤) :
    ((((pullbackModulesTwistIso f c hU).app (SheafOfModules.unit X.ringSheaf)) ≪≫
      (modTwistFunctor (cocycleComap f c)).mapIso f.pullbackModulesUnitIso).hom) =
      canonicalPullbackLineHom f c := by
  exact Iut.SourceFaithful.PullbackTwistFrameKernel.pullbackUnitComparison_hom_eq f c hU

open GateASourceConstTower.Actual GateASourceLineNodePullback
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- Immediate specialization to the literal original source line comparison. -/
theorem originalPullbackQuadratic_hom_eq (n m : ℕ+) (h : (n : ℕ) ∣ m) :
    (actualPullbackQuadratic D w htwo hw n m h).hom =
      canonicalPullbackLineHom (sourceLevel D w htwo hw n m h)
        (GateASourceEtaLevelLine.divisorCocycle ((actualTower D w htwo hw).R n)
          ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)
          ((actualTower D w htwo hw).q_mem n)) := by
  exact sourcePullbackUnitComparison_hom_eq _ _
    (GateASourceEtaLevelLine.nodeOpen_cover ((actualTower D w htwo hw).R n)
      ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)
      ((actualTower D w htwo hw).q_mem n))
end Iut.SourceFaithful.GateASourceLinePullbackFrame
#print axioms Iut.SourceFaithful.GateASourceLinePullbackFrame.sourcePullbackUnitComparison_hom_eq
#print axioms Iut.SourceFaithful.GateASourceLinePullbackFrame.originalPullbackQuadratic_hom_eq
