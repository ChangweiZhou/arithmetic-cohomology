import GateASourceLineTwistPullback

/-! SOURCE ONLY. Explicit frame-preserving adjoint map for the actual
pullback-twist comparison. Equality with the accepted leftAdjointUniq Iso
remains an exact proof target; no marking/compatibility premise is added. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.GateASourceLinePullbackFrame
open GateASourceLineTwistPullback
variable {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X)
  {ι : Type} {U : ι → Opens X} (c : ModCocycle U)

/-- The genuine source-section coefficient pullback, as a sheaf map. -/
def unitTwistToPushforward :
    modTwist (SheafOfModules.unit X.ringSheaf) c ⟶
      (SheafOfModules.pushforward f.toRingSheafHom).obj
        (modTwist (SheafOfModules.unit Y.ringSheaf) (cocycleComap f c)) :=
  (modTwistFunctor c).map (SheafOfModules.unitToPushforwardObjUnit f.toRingSheafHom) ≫
    (pushforwardModTwistIso f c (SheafOfModules.unit Y.ringSheaf)).inv

/-- Literal coefficient formula, before any original-field specialization.
No selected scalar or local frame is supplied as a premise. -/
theorem unitTwistToPushforward_frame (V : Opens X)
    (s : (modTwist (SheafOfModules.unit X.ringSheaf) c).val.obj (op V)) (i : ι) :
    modTwistComp ((unitTwistToPushforward f c).val.app (op V) s) i =
      sourceSection f (modTwistComp s i) := rfl

/-- The actual adjoint of that explicit frame map. Its identification with
actualPullbackQuadratic is a proof target, not an assumed property. -/
def canonicalPullbackLineHom :
    f.pullbackModules.obj (modTwist (SheafOfModules.unit X.ringSheaf) c) ⟶
      modTwist (SheafOfModules.unit Y.ringSheaf) (cocycleComap f c) :=
  (f.pullbackModulesAdj.homEquiv _ _).symm (unitTwistToPushforward f c)

theorem canonicalPullbackLineHom_adjoint :
    f.pullbackModulesAdj.homEquiv _ _ (canonicalPullbackLineHom f c) =
      unitTwistToPushforward f c :=
  (f.pullbackModulesAdj.homEquiv _ _).apply_symm_apply _
/-- This is exactly the accepted comparison, merely given a generic name
for the local-frame computation; it does not replace the constructed Iso. -/
def pullbackUnitComparison (hU : ⨆ i, U i = ⊤) :=
  ((pullbackModulesTwistIso f c hU).app (SheafOfModules.unit X.ringSheaf)) ≪≫
    (modTwistFunctor (cocycleComap f c)).mapIso f.pullbackModulesUnitIso

/-- Canonical-frame behavior of the ALREADY CONSTRUCTED adjunction Iso.
SOURCE proof under development; no compatibility is taken as a hypothesis. -/
theorem pullbackUnitComparison_hom_eq (hU : ⨆ i, U i = ⊤) :
    (pullbackUnitComparison f c hU).hom = canonicalPullbackLineHom f c := by
  let a₁ := (modTwistEquivalence c hU).toAdjunction.comp f.pullbackModulesAdj
  let a₂ := ((f.pullbackModulesAdj.comp
      (modTwistEquivalence (cocycleComap f c) (preim_cover f hU)).toAdjunction).ofNatIsoRight
      (Functor.isoWhiskerRight (modTwistFunctorCongr (cocycleComap_inv f c).symm) _ ≪≫
        modTwistFunctorPushforwardIso f c⁻¹))
  have hbase := Adjunction.homEquiv_leftAdjointUniq_hom_app a₁ a₂
    (SheafOfModules.unit X.ringSheaf)
  have hbase' :
      (modTwistEquivalence c hU).toAdjunction.homEquiv _ _
        (f.pullbackModulesAdj.homEquiv _ _
          ((pullbackModulesTwistIso f c hU).hom.app (SheafOfModules.unit X.ringSheaf))) =
      a₂.unit.app (SheafOfModules.unit X.ringSheaf) := by
    simpa only [a₁, a₂, pullbackModulesTwistIso, Adjunction.comp_homEquiv,
      Equiv.trans_apply] using hbase
  apply (f.pullbackModulesAdj.homEquiv _ _).injective
  rw [canonicalPullbackLineHom_adjoint]
  apply ((modTwistEquivalence c hU).toAdjunction.homEquiv _ _).injective
  simp only [pullbackUnitComparison, Iso.trans_hom, Functor.mapIso_hom]
  rw [f.pullbackModulesAdj.homEquiv_naturality_right,
    (modTwistEquivalence c hU).toAdjunction.homEquiv_naturality_right, hbase']
  apply modHom_ext
  intro V s
  apply modTwist_ext
  intro i
  apply modTwist_ext
  intro j
  simp [a₂, Adjunction.ofNatIsoRight, Adjunction.comp_unit_app,
    Equivalence.toAdjunction, modTwistEquivalence, Equivalence.mk,
    Equivalence.adjointifyη, unitTwistToPushforward,
    modTwistFunctorPushforwardIso, pushforwardModTwistIso,
    pushforwardModTwistHom, pushforwardModTwistInv,
    modTwistFunctorOneIso, modTwistOneIso,
    modTwistFunctorCompIso, modTwistFunctorCongr,
    modTwistComp_modTwistMap_app, modTwistComp_toModTwistOne_app,
    modTwistComp_modTwistTwistHom_app, modTwistSectionsEquiv_apply,
    modTwistSectionsEquiv_res, modHom_modRes, modRes_res, yres_res,
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]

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
  exact pullbackUnitComparison_hom_eq _ _
    (GateASourceEtaLevelLine.nodeOpen_cover ((actualTower D w htwo hw).R n)
      ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).q n)
      ((actualTower D w htwo hw).q_mem n))
end Iut.SourceFaithful.GateASourceLinePullbackFrame
#print axioms Iut.SourceFaithful.GateASourceLinePullbackFrame.unitTwistToPushforward_frame
#print axioms Iut.SourceFaithful.GateASourceLinePullbackFrame.canonicalPullbackLineHom_adjoint

#print axioms Iut.SourceFaithful.GateASourceLinePullbackFrame.pullbackUnitComparison_hom_eq
#print axioms Iut.SourceFaithful.GateASourceLinePullbackFrame.originalPullbackQuadratic_hom_eq
