import Oka.Geometry.RingedSpace.LocallyRingedSpace.CocycleTwist
import Mathlib.CategoryTheory.Adjunction.Unique

/-! SOURCE ONLY. Generic LRS pullback/twist coefficient computation; no
original field, formal model, source marking or eta assumptions. The generic
maps reproduce the accepted source definitions verbatim so its adapter can
identify them definitionally without modifying passing source files. -/
noncomputable section
open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.PullbackTwistFrameKernel
variable {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X)
  {ι : Type} {U : ι → Opens X.toPresheafedSpace}
local notation "Γᵧ(" W ")" => Y.presheaf.obj (op W)
local macro:80 x:term:80 " |ₒ " W:term:81 : term =>
  `(TopCat.Presheaf.restrictOpen $x $W (by order))
local macro:80 x:term:80 " |ₘ " W:term:81 : term =>
  `(modRes $x $W (by order))
abbrev sourcePreimage (V : Opens X.toPresheafedSpace) : Opens Y.toPresheafedSpace := (Opens.map f.base).obj V
lemma sourcePreimage_inf (V W : Opens X.toPresheafedSpace) :
    sourcePreimage f (V ⊓ W) = sourcePreimage f V ⊓ sourcePreimage f W := rfl
abbrev sourceSection {V : Opens X.toPresheafedSpace} (x : X.presheaf.obj (op V)) :
    Y.presheaf.obj (op (sourcePreimage f V)) :=
  (f.c.app (op V)).hom x
lemma sourceSection_res {V W : Opens X.toPresheafedSpace} (h : W ≤ V)
    (x : X.presheaf.obj (op V)) :
    sourceSection f (TopCat.Presheaf.restrictOpen (F := X.presheaf) x W h) =
      TopCat.Presheaf.restrictOpen (F := Y.presheaf) (sourceSection f x) (sourcePreimage f W)
        ((Opens.map f.base).monotone h) := by
  simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, sourceSection]
  exact congr($(f.c.naturality (homOfLE h).op).hom x)

/-- Actual inverse-image transitions on the actual inverse-image open cover. -/
def cocycleComap (c : ModCocycle U) : ModCocycle (fun i ↦ sourcePreimage f (U i)) where
  g i j := sourceSection f (c.g i j)
  self i := by change sourceSection f (c.g i i) = 1; rw [c.self]; exact map_one _
  mul i j k := by
    have hc := congrArg (fun x ↦ sourceSection f x) (c.mul i j k)
    simp only [map_mul, sourceSection_res, sourcePreimage_inf] at hc
    convert! hc using 1

lemma cocycleComap_inv (c : ModCocycle U) :
    cocycleComap f c⁻¹ = (cocycleComap f c)⁻¹ :=
  ModCocycle.ext fun i j ↦ sourceSection_res f _ (c.g j i)
lemma preim_cover (hU : ⨆ i, U i = ⊤) : ⨆ i, sourcePreimage f (U i) = ⊤ := by
  apply eq_top_iff.2
  intro y _
  have hy : f.base y ∈ (⨆ i, U i) := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hy
  exact Opens.mem_iSup.2 ⟨i, hi⟩

variable (c : ModCocycle U) (N : SheafOfModules.{u} Y.ringSheaf)
/-- The map `f_* (N ⊗ L_{f^♯ c}) ⟶ (f_* N) ⊗ L_c`, the identity on components. -/
noncomputable def pushforwardModTwistHom :
    ((SheafOfModules.pushforward f.toRingSheafHom).obj (modTwist N (cocycleComap f c))) ⟶ modTwist ((SheafOfModules.pushforward f.toRingSheafHom).obj N) c :=
  modHomMk (fun V ↦
    { toFun s := modTwistMk (W := V) (c := c)
        (N := ((SheafOfModules.pushforward f.toRingSheafHom).obj N))
        (fun i ↦ modTwistComp (W := sourcePreimage f V) s i) fun i j ↦ by
          refine (modTwistComp_compat (W := sourcePreimage f V) s i j).trans ?_
          congr 1
          exact (sourceSection_res f (inf_le_right : V ⊓ (U i ⊓ U j) ≤ U i ⊓ U j) (c.g i j)).symm
      map_zero' := rfl
      map_add' _ _ := rfl })
    (fun V r s ↦ modTwist_ext fun i ↦ by
      change (sourceSection f r |ₒ (sourcePreimage f V ⊓ sourcePreimage f (U i))) •
          modTwistComp (W := sourcePreimage f V) s i =
        @HSMul.hSMul Γᵧ(sourcePreimage f V ⊓ sourcePreimage f (U i))
          (N.val.obj (op (sourcePreimage f V ⊓ sourcePreimage f (U i)))) _ _
          (sourceSection f (r |ₒ (V ⊓ U i))) (modTwistComp (W := sourcePreimage f V) s i)
      rw [sourceSection_res]
      rfl)
    (fun _ _ _ _ ↦ rfl)

/-- The map `(f_* N) ⊗ L_c ⟶ f_* (N ⊗ L_{f^♯ c})`, the identity on components. -/
noncomputable def pushforwardModTwistInv :
    modTwist ((SheafOfModules.pushforward f.toRingSheafHom).obj N) c ⟶
      ((SheafOfModules.pushforward f.toRingSheafHom).obj (modTwist N (cocycleComap f c))) :=
  modHomMk (fun V ↦
    { toFun s := modTwistMk (N := N) (W := sourcePreimage f V) (c := cocycleComap f c)
        (fun i ↦ modTwistComp s i) fun i j ↦ by
          refine (modTwistComp_compat s i j).trans ?_
          change @HSMul.hSMul Γᵧ(sourcePreimage f V ⊓ (sourcePreimage f (U i) ⊓ sourcePreimage f (U j)))
              (N.val.obj (op (sourcePreimage f V ⊓ (sourcePreimage f (U i) ⊓ sourcePreimage f (U j))))) _ _
              (sourceSection f (c.g i j |ₒ (V ⊓ (U i ⊓ U j))))
                (modRes (N := N) (modTwistComp s j)
                  (sourcePreimage f V ⊓ (sourcePreimage f (U i) ⊓ sourcePreimage f (U j))) _) = _
          rw [sourceSection_res]
          rfl
      map_zero' := rfl
      map_add' _ _ := rfl })
    (fun V r s ↦ modTwist_ext fun i ↦ by
      change @HSMul.hSMul Γᵧ(sourcePreimage f V ⊓ sourcePreimage f (U i))
          (N.val.obj (op (sourcePreimage f V ⊓ sourcePreimage f (U i)))) _ _
          (sourceSection f (r |ₒ (V ⊓ U i))) (modTwistComp s i) =
        (sourceSection f r |ₒ (sourcePreimage f V ⊓ sourcePreimage f (U i))) • _
      rw [sourceSection_res]
      rfl)
    (fun _ _ _ _ ↦ rfl)

/-- **Twisting commutes with pushforward**: `f_* (N ⊗ L_{f^♯ c}) ≅ (f_* N) ⊗ L_c`, the identity
on components. -/
noncomputable def pushforwardModTwistIso :
    ((SheafOfModules.pushforward f.toRingSheafHom).obj (modTwist N (cocycleComap f c))) ≅ modTwist ((SheafOfModules.pushforward f.toRingSheafHom).obj N) c :=
  modIsoMk (pushforwardModTwistHom f c N) (pushforwardModTwistInv f c N)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `f_* (N ⊗ L_{f^♯ c}) ≅ (f_* N) ⊗ L_c`, naturally in `N`. -/
noncomputable def modTwistFunctorPushforwardIso :
    modTwistFunctor (cocycleComap f c) ⋙ SheafOfModules.pushforward f.toRingSheafHom ≅
      SheafOfModules.pushforward f.toRingSheafHom ⋙ modTwistFunctor c :=
  NatIso.ofComponents (fun N ↦ pushforwardModTwistIso f c N) fun _ ↦
    modHom_ext fun _ _ ↦ rfl


variable (hU : ⨆ i, U i = ⊤)
/-- The actual LRS-to-LRS sheaf pullback-of-twist isomorphism, obtained
from the explicit mutually inverse descended module maps above. -/
def pullbackModulesTwistIso :
    modTwistFunctor c ⋙ f.pullbackModules ≅
      f.pullbackModules ⋙ modTwistFunctor (cocycleComap f c) :=
  Adjunction.leftAdjointUniq
    ((modTwistEquivalence c hU).toAdjunction.comp f.pullbackModulesAdj)
    ((f.pullbackModulesAdj.comp
      (modTwistEquivalence (cocycleComap f c) (preim_cover f hU)).toAdjunction).ofNatIsoRight
      (Functor.isoWhiskerRight (modTwistFunctorCongr (cocycleComap_inv f c).symm) _ ≪≫
        modTwistFunctorPushforwardIso f c⁻¹))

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
    simpa only [a₁, a₂, pullbackModulesTwistIso, Adjunction.comp_homEquiv,
      Functor.comp_obj, modTwistEquivalence_functor, modTwistEquivalence_inverse,
      modTwistFunctor_obj, Equiv.trans_apply] using hbase
  apply (f.pullbackModulesAdj.homEquiv _ _).injective
  dsimp only [Functor.comp_obj, modTwistFunctor_obj]
  rw [canonicalPullbackLineHom_adjoint]
  apply ((modTwistEquivalence c hU).toAdjunction.homEquiv _ _).injective
  dsimp only [Functor.comp_obj, modTwistEquivalence_functor,
    modTwistEquivalence_inverse, modTwistFunctor_obj]
  simp only [pullbackUnitComparison, Iso.trans_hom, Functor.mapIso_hom,
    Functor.comp_obj, modTwistFunctor_obj]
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

end Iut.SourceFaithful.PullbackTwistFrameKernel
#print axioms Iut.SourceFaithful.PullbackTwistFrameKernel.unitTwistToPushforward_frame
#print axioms Iut.SourceFaithful.PullbackTwistFrameKernel.canonicalPullbackLineHom_adjoint
#print axioms Iut.SourceFaithful.PullbackTwistFrameKernel.pullbackUnitComparison_hom_eq
