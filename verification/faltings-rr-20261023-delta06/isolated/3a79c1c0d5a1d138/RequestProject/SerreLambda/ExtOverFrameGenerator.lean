module
public import RequestProject.RelativeCanonical.ModuleRankFrames

/-! Generator computation for the existing restriction-to-over frame. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace ArithCoh.RelativeCanonical

section Free
variable {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{0})
  [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  [J.HasSheafCompose (forget₂ RingCat.{0} AddCommGrpCat.{0})]
local instance : HasFiniteBiproducts (SheafOfModules.{0} R) :=
  HasFiniteBiproducts.of_hasFiniteProducts

lemma ιFree_freeSheafProjection (n : ℕ) (b j : Fin n) :
    SheafOfModules.ιFree b ≫ freeSheafProjection R n j =
      if b = j then 𝟙 (SheafOfModules.unit R) else 0 := by
  classical
  let f := fun _ : Fin n => SheafOfModules.unit R
  change Sigma.ι f b ≫ ((biproduct.isoCoproduct f).inv ≫
    (biproduct.isoProduct f).hom) ≫ Pi.π f j = _
  simp only [biproduct.isoCoproduct_inv, biproduct.isoProduct_hom,
    Category.assoc, Pi.lift_π, Sigma.ι_desc_assoc]
  simpa using biproduct.ι_π f b j

lemma freeSheafEvaluationIso_ιFree (n : ℕ) (b : Fin n) (Q : Cᵒᵖ) :
    (freeSheafEvaluationIso R n Q).hom
      ((SheafOfModules.ιFree b).val.app Q (1 : R.val.obj Q)) = Pi.single b 1 := by
  classical
  funext j
  have he := ConcreteCategory.congr_hom (freeSheafEvaluationIso_projection R n Q j)
    ((SheafOfModules.ιFree b).val.app Q (1 : R.val.obj Q))
  change (freeSheafEvaluationIso R n Q).hom
      ((SheafOfModules.ιFree b).val.app Q (1 : R.val.obj Q)) j =
    (SheafOfModules.ιFree b ≫ freeSheafProjection R n j).val.app Q
      (1 : R.val.obj Q) at he
  rw [he, ιFree_freeSheafProjection]
  split_ifs with hb
  · subst j
    simp
  · rw [Pi.single_eq_of_ne (Ne.symm hb)]
    rfl
end Free

variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens}
local instance (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{0} :=
  inferInstance

lemma overEquivInverseUnit_hom_one (Q : (Over U)ᵒᵖ) :
    (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom.val.app Q
      (1 : U.toScheme.ringCatSheaf.val.obj
        (op (U.overEquivalence.functor.obj Q.unop))) =
      (1 : (X.ringCatSheaf.over U).val.obj Q) := by
  let E := Scheme.Modules.overEquiv U
  have hu : (E.unitIso.app (SheafOfModules.unit (X.ringCatSheaf.over U))).hom.val.app Q
      (1 : (X.ringCatSheaf.over U).val.obj Q) =
      (1 : U.toScheme.ringCatSheaf.val.obj
        (op (U.overEquivalence.functor.obj Q.unop))) := by
    change (PresheafOfModules.unit (X.ringCatSheaf.over U).val).map
      (U.overEquivalence.unitInv.app Q.unop).op
        (1 : (X.ringCatSheaf.over U).val.obj Q) =
      (1 : U.toScheme.ringCatSheaf.val.obj
        (op (U.overEquivalence.functor.obj Q.unop)))
    exact PresheafOfModules.unit_map_one (X.ringCatSheaf.over U).val
      (U.overEquivalence.unitInv.app Q.unop).op
  have hi := congrArg
    ((E.unitIso.app (SheafOfModules.unit (X.ringCatSheaf.over U))).inv.val.app Q) hu
  have hcMap := congrArg (fun k => k.val.app Q)
    (E.unitIso.app (SheafOfModules.unit (X.ringCatSheaf.over U))).hom_inv_id
  have hc := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hcMap)
    (1 : (X.ringCatSheaf.over U).val.obj Q)
  change _ = (1 : (X.ringCatSheaf.over U).val.obj Q) at hc
  change (E.unitIso.app (SheafOfModules.unit (X.ringCatSheaf.over U))).inv.val.app Q
    (1 : U.toScheme.ringCatSheaf.val.obj
      (op (U.overEquivalence.functor.obj Q.unop))) = _
  exact hi.symm.trans hc

/-- A section that is an actual free generator in the restriction frame has
its usual coordinate vector in the existing over-open frame. -/
theorem moduleRankFrameOfRestrictionIso_generator {n : ℕ}
    (t : F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (b : Fin n) (s : Γ(F, U))
    (h : t.hom.val.app (op ⊤) (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(U.toScheme, ⊤))) :
    (moduleRankFrameOfRestrictionIso t).e U le_rfl s = Pi.single b 1 := by
  classical
  let E := Scheme.Modules.overEquiv U
  let Q : (Over U)ᵒᵖ := op (Over.mk (homOfLE (show U ≤ U from le_rfl)))
  let V : U.toScheme.Opens := U.overEquivalence.functor.obj Q.unop
  let g : V ⟶ ⊤ := homOfLE le_top
  let k : U.ι ''ᵁ V ⟶ U := U.ι.opensFunctor.map g ≫ eqToHom U.ι_image_top
  have hV : t.hom.val.app (op V) (F.presheaf.map k.op s) =
      (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val.app (op V) (1 : Γ(U.toScheme, V)) := by
    have hn := PresheafOfModules.naturality_apply t.hom.val g.op
      (F.presheaf.map (eqToHom U.ι_image_top).op s)
    rw [h] at hn
    have hi := PresheafOfModules.naturality_apply
      (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val g.op
      (1 : Γ(U.toScheme, ⊤))
    simp only [SheafOfModules.unit_val, PresheafOfModules.unit_map_one] at hi
    simpa only [k, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using
      hn.trans hi.symm
  let a := (E.unitIso.app (F.over U)).hom ≫
    E.inverse.map (((Scheme.Modules.overFunctorEquiv U).app F).hom ≫ t.hom)
  have ha : a.val.app Q s =
      (E.inverse.map (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b)).val.app Q
        (1 : Γ(U.toScheme, V)) := by
    change t.hom.val.app (op V)
      (F.presheaf.map (U.overEquivalence.unitInv.app Q.unop).left.op s) =
        (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val.app (op V) (1 : Γ(U.toScheme, V))
    have hk : (U.overEquivalence.unitInv.app Q.unop).left = k := Subsingleton.elim _ _
    rw [hk]
    exact hV
  let p := (asIso (sigmaComparison E.inverse
      (fun _ : Fin n => SheafOfModules.unit U.toScheme.ringCatSheaf))).symm ≪≫
    Sigma.mapIso (fun _ : Fin n => U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf)
  have hp : E.inverse.map (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b) ≫ p.hom =
      (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom ≫
        SheafOfModules.ιFree (R := X.ringCatSheaf.over U) b := by
    change E.inverse.map (Sigma.ι (fun _ : Fin n =>
        SheafOfModules.unit U.toScheme.ringCatSheaf) b) ≫
      inv (sigmaComparison E.inverse (fun _ : Fin n =>
        SheafOfModules.unit U.toScheme.ringCatSheaf)) ≫
      CategoryTheory.Limits.Sigma.map (fun _ : Fin n =>
        (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom) = _
    rw [map_ι_comp_inv_sigmaComparison_assoc, Sigma.ι_map]
    rfl
  have hgen : (overFreeIsoOfRestrictIso t).hom.val.app Q s =
      (SheafOfModules.ιFree (R := X.ringCatSheaf.over U) b).val.app Q
        (1 : (X.ringCatSheaf.over U).val.obj Q) := by
    change p.hom.val.app Q (a.val.app Q s) = _
    rw [ha]
    have hpMap := congrArg (fun z => z.val.app Q) hp
    have hp' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hpMap)
      (1 : Γ(U.toScheme, V))
    change p.hom.val.app Q
      ((E.inverse.map (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b)).val.app Q (1 : Γ(U.toScheme, V))) =
      (SheafOfModules.ιFree (R := X.ringCatSheaf.over U) b).val.app Q
        ((U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom.val.app Q
          (1 : Γ(U.toScheme, V))) at hp'
    rw [overEquivInverseUnit_hom_one] at hp'
    exact hp'
  change (freeSheafEvaluationIso (X.ringCatSheaf.over U) n Q).hom
    ((overFreeIsoOfRestrictIso t).hom.val.app Q s) = _
  rw [hgen]
  exact freeSheafEvaluationIso_ιFree (X.ringCatSheaf.over U) n b Q

end ArithCoh.RelativeCanonical
