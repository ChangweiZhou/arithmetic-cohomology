import GateASourceLineAllLevelAdjoints
import GateASourceLineActualTensorIso
/-! SOURCE ONLY. Bind power1 to the previously accepted literal tensor-line
comparison by derived coefficient maps; no new marking/line choice is made. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.GateASourceLinePowerOneBinding
open GateASourceLineAllLevelTransport GateASourceLineAllLevelAdjoints
  GateASourceLineNodePullback GateASourceLineNodeRefinement GateASourceConstTower.Actual
  GateASourceLineTwistPullback GateASourceLineActualTensorIso
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

def sourcePowerOneIso (n : ℕ+) : sourcePowerLine D w htwo hw n 1 ≅ sourceLine D w htwo hw n :=
  (modTwistFunctorCongr (pow_one (sourceCocycle D w htwo hw n))).app
    (SheafOfModules.unit (sourceChain D w htwo hw n).ringSheaf)

def targetPowerOneIso (n m : ℕ+) :
    sourcePowerLine D w htwo hw m (((m : ℕ)/(n : ℕ))*1) ≅
      sourcePowerLine D w htwo hw m ((m : ℕ)/(n : ℕ)) :=
  (modTwistFunctorCongr (congrArg (fun k : ℕ ↦ sourceCocycle D w htwo hw m ^ k)
    (Nat.mul_one ((m : ℕ)/(n : ℕ))))).app
      (SheafOfModules.unit (sourceChain D w htwo hw m).ringSheaf)

def transportedPowerOneIso (n m : ℕ+) (h : (n : ℕ) ∣ m) :=
  ((sourceLevel D w htwo hw n m h).pullbackModules.mapIso
    (sourcePowerOneIso D w htwo hw n)).symm ≪≫
    actualPowerPullbackIso D w htwo hw n m h 1 ≪≫ targetPowerOneIso D w htwo hw n m

def earlierTensorAdjoint (n m : ℕ+) (h : (n : ℕ) ∣ m) :=
  GateASourceLinePullbackFrame.unitTwistToPushforward (sourceLevel D w htwo hw n m h)
      (sourceCocycle D w htwo hw n) ≫
    (SheafOfModules.pushforward (sourceLevel D w htwo hw n m h).toRingSheafHom).map
      (actualNormalizedTensorIso D w htwo hw n m h).hom

theorem earlierTensorIso_adjoint (n m : ℕ+) (h : (n : ℕ) ∣ m) :
    (sourceLevel D w htwo hw n m h).pullbackModulesAdj.homEquiv
      (sourceLine D w htwo hw n) (sourcePowerLine D w htwo hw m ((m : ℕ)/(n : ℕ)))
      (actualTensorPullbackIso D w htwo hw n m h).hom = earlierTensorAdjoint D w htwo hw n m h := by
  let f := sourceLevel D w htwo hw n m h
  have hf := congrArg (fun k ↦ f.pullbackModulesAdj.homEquiv _ _ k)
    (GateASourceLinePullbackFrame.originalPullbackQuadratic_hom_eq D w htwo hw n m h)
  have hm := hf.trans (GateASourceLinePullbackFrame.canonicalPullbackLineHom_adjoint
    f (sourceCocycle D w htwo hw n))
  exact (f.pullbackModulesAdj.homEquiv_naturality_right
    (actualPullbackQuadratic D w htwo hw n m h).hom
    (actualNormalizedTensorIso D w htwo hw n m h).hom).trans
      (congrArg (fun z ↦ z ≫ (SheafOfModules.pushforward f.toRingSheafHom).map
        (actualNormalizedTensorIso D w htwo hw n m h).hom) hm)

theorem earlierTensorAdjoint_frame (n m : ℕ+) (h : (n : ℕ) ∣ m)
    (W : Opens (sourceChain D w htwo hw n))
    (s : (sourceLine D w htwo hw n).val.obj (op W)) (i : ℤ) :
    modTwistComp ((earlierTensorAdjoint D w htwo hw n m h).val.app (op W) s) i =
      modRes (sourceSection (sourceLevel D w htwo hw n m h) (modTwistComp s i))
        (sourcePreimage (sourceLevel D w htwo hw n m h) W ⊓ nodeOpen D w htwo hw m i)
        (inf_le_inf le_rfl (node_refines_preimage D w htwo hw n m h i)) := by
  let f := sourceLevel D w htwo hw n m h
  let t := (GateASourceLinePullbackFrame.unitTwistToPushforward f
    (sourceCocycle D w htwo hw n)).val.app (op W) s
  have hp := PresheafOfModules.pushforward_map_app_apply f.toRingSheafHom.hom
    (actualNormalizedTensorIso D w htwo hw n m h).hom.val (op W) t
  refine (congrArg (fun z ↦ modTwistComp z i) hp).trans
    ((actualNormalizedTensorIso_frame D w htwo hw n m h (sourcePreimage f W) t i).trans ?_)
  simp only [t, modTwistSectionsEquiv_apply, modTwistComp_res, modRes_res,
    GateASourceLinePullbackFrame.unitTwistToPushforward_frame]

def transportedPowerOneAdjoint (n m : ℕ+) (h : (n : ℕ) ∣ m) :=
  (sourcePowerOneIso D w htwo hw n).inv ≫ powerAdjoint D w htwo hw n m h 1 ≫
    (SheafOfModules.pushforward (sourceLevel D w htwo hw n m h).toRingSheafHom).map
      (targetPowerOneIso D w htwo hw n m).hom

theorem transportedPowerOneAdjoint_eq (n m : ℕ+) (h : (n : ℕ) ∣ m) :
    transportedPowerOneAdjoint D w htwo hw n m h = earlierTensorAdjoint D w htwo hw n m h := by
  apply modHom_ext
  intro W s
  apply modTwist_ext
  intro i
  let f := sourceLevel D w htwo hw n m h
  let s₁ := (sourcePowerOneIso D w htwo hw n).inv.val.app (op W) s
  let t := (powerAdjoint D w htwo hw n m h 1).val.app (op W) s₁
  have hp := PresheafOfModules.pushforward_map_app_apply f.toRingSheafHom.hom
    (targetPowerOneIso D w htwo hw n m).hom.val (op W) t
  have ht : modTwistComp ((targetPowerOneIso D w htwo hw n m).hom.val.app
      (op (sourcePreimage f W)) t) i = modTwistComp t i := rfl
  have hs : modTwistComp s₁ i = modTwistComp s i := rfl
  exact (congrArg (fun z ↦ modTwistComp z i) hp).trans (ht.trans
    ((powerAdjoint_frame D w htwo hw n m h 1 W s₁ i).trans
      ((congrArg (fun z ↦ modRes (sourceSection f z)
        (sourcePreimage f W ⊓ nodeOpen D w htwo hw m i)
        (inf_le_inf le_rfl (node_refines_preimage D w htwo hw n m h i))) hs).trans
          (earlierTensorAdjoint_frame D w htwo hw n m h W s i).symm)))

/-- The all-level power1 family is the PREVIOUSLY ACCEPTED named comparison,
after only explicit pow_one/mul_one transports, not a replacement family. -/
theorem actualTensorPullbackIso_powerOne (n m : ℕ+) (h : (n : ℕ) ∣ m) :
    actualTensorPullbackIso D w htwo hw n m h = transportedPowerOneIso D w htwo hw n m h := by
  let f := sourceLevel D w htwo hw n m h
  apply Iso.ext
  apply (f.pullbackModulesAdj.homEquiv _ _).injective
  have hl := f.pullbackModulesAdj.homEquiv_naturality_left
    (sourcePowerOneIso D w htwo hw n).inv
    ((actualPowerPullbackIso D w htwo hw n m h 1).hom ≫
      (targetPowerOneIso D w htwo hw n m).hom)
  have hr := (f.pullbackModulesAdj.homEquiv_naturality_right
    (actualPowerPullbackIso D w htwo hw n m h 1).hom (targetPowerOneIso D w htwo hw n m).hom).trans
      (congrArg (fun z ↦ z ≫ (SheafOfModules.pushforward f.toRingSheafHom).map
        (targetPowerOneIso D w htwo hw n m).hom)
          (actualPowerPullbackIso_adjoint D w htwo hw n m h 1))
  have hm := hl.trans (congrArg (fun z ↦ (sourcePowerOneIso D w htwo hw n).inv ≫ z) hr)
  exact (earlierTensorIso_adjoint D w htwo hw n m h).trans (by
    simpa only [transportedPowerOneIso, Iso.trans_hom, Functor.mapIso_inv, Category.assoc]
      using (hm.trans (transportedPowerOneAdjoint_eq D w htwo hw n m h)).symm)
end Iut.SourceFaithful.GateASourceLinePowerOneBinding
#print axioms Iut.SourceFaithful.GateASourceLinePowerOneBinding.earlierTensorIso_adjoint
#print axioms Iut.SourceFaithful.GateASourceLinePowerOneBinding.earlierTensorAdjoint_frame
#print axioms Iut.SourceFaithful.GateASourceLinePowerOneBinding.transportedPowerOneAdjoint_eq
#print axioms Iut.SourceFaithful.GateASourceLinePowerOneBinding.actualTensorPullbackIso_powerOne
