import GateASourceLineAllLevelTransport
import GateASourceLinePullbackFrame
/-! SOURCE ONLY. The actual power-line maps are adjoints of explicit original
coefficient pullbacks. This is a consumer of the checked full frame theorem;
no direct/staged equality or compatibility is an input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.GateASourceLineAllLevelAdjoints
open GateASourceLineAllLevelTransport GateASourceLineNodePullback
  GateASourceLineNodeRefinement GateASourceConstTower.Actual GateASourceLineTwistPullback
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The actual normalized power comparison, retaining the quotient M/N. -/
def normalizedPowerIso (n m : ℕ+) (h : (n : ℕ) ∣ m) (r : ℕ) :=
  Iut.SourceFaithful.RefinementGluingKernel.refinementIso
    (fun i ↦ node_refines_preimage D w htwo hw n m h i)
    (cocycleComap (sourceLevel D w htwo hw n m h) (sourceCocycle D w htwo hw n ^ r))
    (GateASourceEtaLevelLine.nodeOpen_cover ((actualTower D w htwo hw).R m)
      ((actualTower D w htwo hw).I m) ((actualTower D w htwo hw).q m)
      ((actualTower D w htwo hw).q_mem m)) ≪≫
    (modTwistFunctorCongr (actualPowerCompatibility D w htwo hw n m h r)).app
      (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)

private theorem congr_frame {Y : LocallyRingedSpace.{u}} {V : ℤ → Opens Y}
    {a b : ModCocycle V} (hab : a = b) {W : Opens Y}
    (s : (modTwist (SheafOfModules.unit Y.ringSheaf) a).val.obj (op W)) (i : ℤ) :
    modTwistComp (((modTwistFunctorCongr hab).app
      (SheafOfModules.unit Y.ringSheaf)).hom.val.app (op W) s) i = modTwistComp s i := rfl

/-- Normalized power comparisons retain the same literal coefficient1 frame. -/
theorem normalizedPowerIso_frame (n m : ℕ+) (h : (n : ℕ) ∣ m) (r : ℕ)
    (W : Opens (sourceChain D w htwo hw m))
    (s : (modTwist (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)
      (cocycleComap (sourceLevel D w htwo hw n m h)
        (sourceCocycle D w htwo hw n ^ r))).val.obj (op W)) (i : ℤ) :
    modTwistComp ((normalizedPowerIso D w htwo hw n m h r).hom.val.app (op W) s) i =
      modTwistSectionsEquiv (cocycleComap (sourceLevel D w htwo hw n m h)
        (sourceCocycle D w htwo hw n ^ r)) i
        (inf_le_right.trans (node_refines_preimage D w htwo hw n m h i))
        (modRes s (W ⊓ nodeOpen D w htwo hw m i) inf_le_left) :=
  (congr_frame (actualPowerCompatibility D w htwo hw n m h r) _ i).trans
    (Iut.SourceFaithful.RefinementGluingKernel.refinementIso_frame _ _ _ s i)

/-- The exact original coefficient-map mate of the all-level power comparison. -/
def powerAdjoint (n m : ℕ+) (h : (n : ℕ) ∣ m) (r : ℕ) :
    sourcePowerLine D w htwo hw n r ⟶
      (SheafOfModules.pushforward (sourceLevel D w htwo hw n m h).toRingSheafHom).obj
        (sourcePowerLine D w htwo hw m (((m : ℕ)/(n : ℕ))*r)) :=
  GateASourceLinePullbackFrame.unitTwistToPushforward
      (sourceLevel D w htwo hw n m h) (sourceCocycle D w htwo hw n ^ r) ≫
    (SheafOfModules.pushforward (sourceLevel D w htwo hw n m h).toRingSheafHom).map
      (normalizedPowerIso D w htwo hw n m h r).hom

/-- The full actual comparison, not only its normalized second stage, has
this explicit mate because the previously missing canonical frame law is checked. -/
theorem actualPowerPullbackIso_adjoint (n m : ℕ+) (h : (n : ℕ) ∣ m) (r : ℕ) :
    (sourceLevel D w htwo hw n m h).pullbackModulesAdj.homEquiv
      (sourcePowerLine D w htwo hw n r)
      (sourcePowerLine D w htwo hw m (((m : ℕ)/(n : ℕ))*r))
      (actualPowerPullbackIso D w htwo hw n m h r).hom = powerAdjoint D w htwo hw n m h r := by
  let f := sourceLevel D w htwo hw n m h
  let c := sourceCocycle D w htwo hw n ^ r
  let first := ((pullbackModulesTwistIso f c
      (GateASourceEtaLevelLine.nodeOpen_cover ((actualTower D w htwo hw).R n)
        ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)
        ((actualTower D w htwo hw).q_mem n))).app
      (SheafOfModules.unit (sourceChain D w htwo hw n).ringSheaf)) ≪≫
      (modTwistFunctor (cocycleComap f c)).mapIso f.pullbackModulesUnitIso
  have hf := congrArg (fun k ↦ f.pullbackModulesAdj.homEquiv _ _ k)
    (GateASourceLinePullbackFrame.sourcePullbackUnitComparison_hom_eq f c
      (GateASourceEtaLevelLine.nodeOpen_cover ((actualTower D w htwo hw).R n)
        ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)
        ((actualTower D w htwo hw).q_mem n)))
  have hfirst : f.pullbackModulesAdj.homEquiv _ _ first.hom =
      GateASourceLinePullbackFrame.unitTwistToPushforward f c :=
    hf.trans (GateASourceLinePullbackFrame.canonicalPullbackLineHom_adjoint f c)
  exact (f.pullbackModulesAdj.homEquiv_naturality_right first.hom
    (normalizedPowerIso D w htwo hw n m h r).hom).trans
      (congrArg (fun z ↦ z ≫ (SheafOfModules.pushforward f.toRingSheafHom).map
        (normalizedPowerIso D w htwo hw n m h r).hom) hfirst)
/-- Explicit original coefficient pullback for the full comparison's mate.
This formula makes staged composition a check of the SAME structure-sheaf maps. -/
theorem powerAdjoint_frame (n m : ℕ+) (h : (n : ℕ) ∣ m) (r : ℕ)
    (W : Opens (sourceChain D w htwo hw n))
    (s : (sourcePowerLine D w htwo hw n r).val.obj (op W)) (i : ℤ) :
    modTwistComp ((powerAdjoint D w htwo hw n m h r).val.app (op W) s) i =
      modRes (sourceSection (sourceLevel D w htwo hw n m h) (modTwistComp s i))
        (sourcePreimage (sourceLevel D w htwo hw n m h) W ⊓ nodeOpen D w htwo hw m i)
        (inf_le_inf le_rfl (node_refines_preimage D w htwo hw n m h i)) := by
  let f := sourceLevel D w htwo hw n m h
  let c := sourceCocycle D w htwo hw n ^ r
  let t := (GateASourceLinePullbackFrame.unitTwistToPushforward f c).val.app (op W) s
  have hp := PresheafOfModules.pushforward_map_app_apply f.toRingSheafHom.hom
    (normalizedPowerIso D w htwo hw n m h r).hom.val (op W) t
  have hc := congrArg (fun z ↦ modTwistComp z i) hp
  refine hc.trans ?_
  have hn := normalizedPowerIso_frame D w htwo hw n m h r (sourcePreimage f W) t i
  refine hn.trans ?_
  simp only [modTwistSectionsEquiv_apply, modTwistComp_res, modRes_res]
  have ht : modTwistComp t i = sourceSection f (modTwistComp s i) :=
    GateASourceLinePullbackFrame.unitTwistToPushforward_frame f c W s i
  exact congrArg (fun z ↦ modRes z
    (sourcePreimage f W ⊓ nodeOpen D w htwo hw m i)
    (inf_le_inf le_rfl (node_refines_preimage D w htwo hw n m h i))) ht

end Iut.SourceFaithful.GateASourceLineAllLevelAdjoints
#print axioms Iut.SourceFaithful.GateASourceLineAllLevelAdjoints.actualPowerPullbackIso_adjoint
#print axioms Iut.SourceFaithful.GateASourceLineAllLevelAdjoints.normalizedPowerIso_frame
#print axioms Iut.SourceFaithful.GateASourceLineAllLevelAdjoints.powerAdjoint_frame
