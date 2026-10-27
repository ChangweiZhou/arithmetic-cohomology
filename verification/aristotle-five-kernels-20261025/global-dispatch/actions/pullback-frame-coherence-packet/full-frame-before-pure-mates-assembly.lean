import Iut.SourceFaithful.Algebra.PullbackTwistCounitKernel
import Iut.SourceFaithful.Algebra.TwistComparisonTriangle
import Iut.SourceFaithful.Algebra.AdjunctionUnitTransport
/-! Source assembly of the full canonical frame statement from separately
checked counit and triangle kernels. No square or marking is a hypothesis. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.PullbackTwistFrameKernel
open PullbackTwistCounitKernel
export PullbackTwistCounitKernel (sourcePreimage sourceSection sourceSection_res
  cocycleComap cocycleComap_inv preim_cover pushforwardModTwistHom
  pushforwardModTwistInv pushforwardModTwistIso modTwistFunctorPushforwardIso
  pullbackModulesTwistIso unitTwistToPushforward unitTwistToPushforward_frame
  canonicalPullbackLineHom canonicalPullbackLineHom_adjoint pullbackUnitComparison
  negativePushforwardComparison pushforward_counit_square)
variable {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X) {ι : Type}
  {U : ι → Opens X} (c : ModCocycle U) (hU : ⨆ i, U i = ⊤)

/-- Typed inverse-comparison naturality, with functor composition wrappers
removed before any pullback-unit specialization. -/
theorem pushforwardComparison_naturality {M N : SheafOfModules.{u} Y.ringSheaf}
    (k : M ⟶ N) :
    (pushforwardModTwistIso f c M).inv ≫
        (SheafOfModules.pushforward f.toRingSheafHom).map ((modTwistFunctor
          (cocycleComap f c)).map k) =
      (modTwistFunctor c).map ((SheafOfModules.pushforward f.toRingSheafHom).map k) ≫
        (pushforwardModTwistIso f c N).inv := by
  exact ((modTwistFunctorPushforwardIso f c).inv.naturality k).symm

/-- The already checked PURE categorical triangle, applied to the same
pushforward/twist comparison; no new comparison is chosen. -/
private theorem pushforwardComparison_triangle (M : SheafOfModules.{u} Y.ringSheaf) :
    (modTwistFunctor c).map ((SheafOfModules.pushforward f.toRingSheafHom).map
      ((modTwistEquivalence (cocycleComap f c) (preim_cover f hU)).unit.app M)) ≫
      (pushforwardModTwistIso f c
        ((modTwistEquivalence (cocycleComap f c) (preim_cover f hU)).inverse.obj
          ((modTwistEquivalence (cocycleComap f c) (preim_cover f hU)).functor.obj M))).inv ≫
      (SheafOfModules.pushforward f.toRingSheafHom).map
        ((modTwistEquivalence (cocycleComap f c) (preim_cover f hU)).counit.app
          ((modTwistEquivalence (cocycleComap f c) (preim_cover f hU)).functor.obj M)) =
      (pushforwardModTwistIso f c M).inv :=
  TwistComparisonTriangle.cancel (SheafOfModules.pushforward f.toRingSheafHom)
    (modTwistFunctor c) (modTwistEquivalence (cocycleComap f c) (preim_cover f hU))
    (modTwistFunctorPushforwardIso f c) M

set_option backward.isDefEq.respectTransparency false in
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
    change _ = a₂.unit.app (SheafOfModules.unit X.ringSheaf) at hbase
    exact hbase
  apply (f.pullbackModulesAdj.homEquiv _ _).injective
  refine Eq.trans ?_ (canonicalPullbackLineHom_adjoint f c).symm
  -- Use the inverse hom-set equivalence: its formula contains the explicit
  -- contraction counit, never the adjointified unit's coefficient expression.
  have hb := ((modTwistEquivalence c hU).toAdjunction.homEquiv _ _).eq_symm_apply.mpr hbase'
  simp only [pullbackUnitComparison, Iso.trans_hom, Functor.mapIso_hom]
  erw [f.pullbackModulesAdj.homEquiv_naturality_right, hb]
  rw [Adjunction.homEquiv_symm_apply]
  -- The exact right-comparison transport cancels with its inverse. The
  -- remaining twist unit/counit pair cancels by the equivalence triangle.
  have hu : a₂.unit.app (SheafOfModules.unit X.ringSheaf) =
      f.pullbackModulesAdj.unit.app (SheafOfModules.unit X.ringSheaf) ≫
        (SheafOfModules.pushforward f.toRingSheafHom).map
          ((modTwistEquivalence (cocycleComap f c) (preim_cover f hU)).unit.app
            (f.pullbackModules.obj (SheafOfModules.unit X.ringSheaf))) ≫
        (negativePushforwardComparison f c).hom.app
          ((modTwistFunctor (cocycleComap f c)).obj
            (f.pullbackModules.obj (SheafOfModules.unit X.ringSheaf))) :=
    AdjunctionUnitTransport.comp_transport_unit f.pullbackModulesAdj
      (modTwistEquivalence (cocycleComap f c) (preim_cover f hU)).toAdjunction
      (negativePushforwardComparison f c) (SheafOfModules.unit X.ringSheaf)
  rw [hu]
  let M := f.pullbackModules.obj (SheafOfModules.unit X.ringSheaf)
  let S := modTwistFunctor (cocycleComap f c)
  let P := SheafOfModules.pushforward f.toRingSheafHom
  let A := f.pullbackModulesAdj.unit.app (SheafOfModules.unit X.ringSheaf) ≫
    P.map ((modTwistEquivalence (cocycleComap f c) (preim_cover f hU)).unit.app M) ≫
      (negativePushforwardComparison f c).hom.app (S.obj M)
  let tail := P.map (S.map f.pullbackModulesUnitIso.hom)
  have hS : (modTwistEquivalence c hU).toAdjunction.counit.app (P.obj (S.obj M)) =
      (modTwistFunctor c).map ((negativePushforwardComparison f c).inv.app (S.obj M)) ≫
        (pushforwardModTwistIso f c
          ((modTwistFunctor (cocycleComap f c)⁻¹).obj (S.obj M))).inv ≫
        P.map ((modTwistEquivalence (cocycleComap f c) (preim_cover f hU)).counit.app
          (S.obj M)) := pushforward_counit_square f c hU (S.obj M)
  change ((modTwistEquivalence c hU).functor.map A ≫
    (modTwistEquivalence c hU).toAdjunction.counit.app (P.obj (S.obj M))) ≫ tail = _
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun k ↦ (modTwistEquivalence c hU).functor.map A ≫ k ≫ tail) hS).trans ?_
  dsimp only [A, tail, P, S, M]
  simp only [modTwistEquivalence_functor, Functor.map_comp, Category.assoc]
  simp only [← Functor.map_comp_assoc, Category.assoc, Iso.hom_inv_id_app,
    Functor.map_id, Category.id_comp]
  erw [pushforwardComparison_triangle f c hU]
  erw [pushforwardComparison_naturality f c]
  rw [← Functor.map_comp]
  simpa only [unitTwistToPushforward, modTwistFunctorPushforwardIso] using
    congrArg (fun k ↦ (modTwistFunctor c).map k ≫
      (pushforwardModTwistIso f c (SheafOfModules.unit Y.ringSheaf)).inv)
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        f.toRingSheafHom)

end Iut.SourceFaithful.PullbackTwistFrameKernel
#print axioms Iut.SourceFaithful.PullbackTwistFrameKernel.pullbackUnitComparison_hom_eq
