import RequestProject.Archimedean.ThetaFamily.OriginalClosedIdealInclusion
import RequestProject.Archimedean.OpenModuleKernelComparison
import RequestProject.ClosedImmersion.OpenRestriction

/-!
# Actual closed-ideal module restriction in an open cartesian square

For an actual cartesian square of a closed immersion with an open immersion,
this file constructs the target structure-sheaf pushforward isomorphism from
existing functors, composition, congruence, and the open restriction counit.
Its only new invertibility argument is for the restricted direct image of
the actual structure map of the source open immersion. The cartesian image
identity makes every component an actual open-immersion ring-map isomorphism.

The final kernel comparison preserves the literal ideal-module inclusions.
No ideal-sheaf comparison, componentwise replacement sheaf, or independently
chosen scalar equivalence is an input.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily

/-- The restriction counit on the actual structure map is the actual
restriction unit isomorphism. This is precisely `appIso_hom` on each open. -/
private theorem originalOpenCartesianRestrict_unit {Y Z : Scheme.{0}}
    (j : Y ⟶ Z) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).map (structureSheafMap j) ≫
        (Scheme.Modules.restrictFunctorAdjCounitIso j).hom.app
          (SheafOfModules.unit Y.ringCatSheaf) =
      (Scheme.Modules.restrictUnitIso j).hom := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change (j.app (j ''ᵁ U) ≫
      Y.presheaf.map (eqToHom (j.preimage_image_eq U).symm).op).hom x =
    (j.appIso U).hom.hom x
  exact congrArg (fun f : Γ(Z, j ''ᵁ U) ⟶ Γ(Y, U) => f.hom x)
    (j.appIso_hom U).symm

/-- Restricting the direct image along the original open immersion cancels
that open immersion, using the existing composition and counit isomorphisms. -/
private def originalOpenCartesianRestrict_targetIso {X Y Z : Scheme.{0}}
    (g : X ⟶ Y) (j : Y ⟶ Z) [IsOpenImmersion j] :
    ((Scheme.Modules.pushforward (g ≫ j)).obj
        (SheafOfModules.unit X.ringCatSheaf)).restrict j ≅
      (Scheme.Modules.pushforward g).obj
        (SheafOfModules.unit X.ringCatSheaf) :=
  (Scheme.Modules.restrictFunctor j).mapIso
      (((Scheme.Modules.pushforwardComp g j).app
        (SheafOfModules.unit X.ringCatSheaf)).symm) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso j).app
      ((Scheme.Modules.pushforward g).obj
        (SheafOfModules.unit X.ringCatSheaf))

private theorem originalOpenCartesianRestrict_structure {X Y Z : Scheme.{0}}
    (g : X ⟶ Y) (j : Y ⟶ Z) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).map (structureSheafMap (g ≫ j)) ≫
        (originalOpenCartesianRestrict_targetIso g j).hom =
      (Scheme.Modules.restrictUnitIso j).hom ≫ structureSheafMap g := by
  let Rj := Scheme.Modules.restrictFunctor j
  let c := (Scheme.Modules.pushforwardComp g j).app
    (SheafOfModules.unit X.ringCatSheaf)
  let e := Scheme.Modules.restrictFunctorAdjCounitIso j
  have hc : Rj.map c.hom ≫ Rj.map c.inv ≫
      e.hom.app ((Scheme.Modules.pushforward g).obj
        (SheafOfModules.unit X.ringCatSheaf)) =
      e.hom.app ((Scheme.Modules.pushforward g).obj
        (SheafOfModules.unit X.ringCatSheaf)) := by
    rw [← Category.assoc, ← Rj.map_comp, c.hom_inv_id, Rj.map_id,
      Category.id_comp]
  have hn := e.hom.naturality (structureSheafMap g)
  change Rj.map ((Scheme.Modules.pushforward j).map (structureSheafMap g)) ≫
      e.hom.app ((Scheme.Modules.pushforward g).obj
        (SheafOfModules.unit X.ringCatSheaf)) =
      e.hom.app (SheafOfModules.unit Y.ringCatSheaf) ≫ structureSheafMap g at hn
  change Rj.map (structureSheafMap (g ≫ j)) ≫
      (Rj.map c.inv ≫ e.hom.app _) = _
  rw [originalStructureSheafMap_comp]
  simp only [Functor.map_comp, Category.assoc]
  change Rj.map (structureSheafMap j) ≫
      Rj.map ((Scheme.Modules.pushforward j).map (structureSheafMap g)) ≫
        Rj.map c.hom ≫ Rj.map c.inv ≫
          e.hom.app ((Scheme.Modules.pushforward g).obj
            (SheafOfModules.unit X.ringCatSheaf)) = _
  rw [hc, hn, ← Category.assoc, originalOpenCartesianRestrict_unit]

/-- Congruence of the actual structure map under equality of scheme maps.
This is the existing original-closed-immersion congruence proof, localized
here because that owner declares its corresponding helper private. -/
private theorem originalOpenCartesian_structureSheafMap_congr
    {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) :
    structureSheafMap f ≫ (Scheme.Modules.pushforwardCongr h).hom.app
      (SheafOfModules.unit X.ringCatSheaf) = structureSheafMap g := by
  subst g
  apply Scheme.Modules.hom_ext
  intro W
  change (Scheme.Modules.Hom.app (structureSheafMap f) W) ≫
      (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).map
        (𝟙 (Opposite.op (f ⁻¹ᵁ W))) =
    Scheme.Modules.Hom.app (structureSheafMap f) W
  have hmap := CategoryTheory.Functor.map_id
    (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf))
    (Opposite.op (f ⁻¹ᵁ W))
  exact (congrArg (fun t => Scheme.Modules.Hom.app (structureSheafMap f) W ≫ t)
    hmap).trans (Category.comp_id _)

variable {X Y U V : Scheme.{0}}
  (f : X ⟶ Y) (f' : U ⟶ V) (i : U ⟶ X) (j : V ⟶ Y)
  [IsOpenImmersion j] (H : IsPullback f' i j f)

include H in
/-- The only nonformal invertibility step: after restricting to the actual
base-change open, the source structure map is an isomorphism on every open.
The map itself is the existing restriction of an existing pushforward map. -/
private theorem originalOpenCartesian_sourceMap_isIso :
    IsIso ((Scheme.Modules.restrictFunctor j).map
      ((Scheme.Modules.pushforward f).map (structureSheafMap i))) := by
  haveI : IsOpenImmersion i := MorphismProperty.of_isPullback H inferInstance
  let a := (Scheme.Modules.restrictFunctor j).map
    ((Scheme.Modules.pushforward f).map (structureSheafMap i))
  change IsIso a
  apply (Scheme.Modules.Hom.isIso_iff_isIso_app).mpr
  intro W
  have hW : i ''ᵁ (f' ⁻¹ᵁ W) = f ⁻¹ᵁ (j ''ᵁ W) :=
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W
  haveI : IsIso (i.app (f ⁻¹ᵁ (j ''ᵁ W))) := by
    rw [← hW]
    infer_instance
  let e := AddEquiv.ofBijective (Scheme.Modules.Hom.app a W).hom
    (by
      change Function.Bijective ((i.app (f ⁻¹ᵁ (j ''ᵁ W))).hom)
      exact ConcreteCategory.bijective_of_isIso (i.app (f ⁻¹ᵁ (j ''ᵁ W))))
  have hEq : e.toAddCommGrpIso.hom = Scheme.Modules.Hom.app a W := rfl
  rw [← hEq]
  infer_instance

/-- Actual open base change for the direct image of the unit sheaf, built
without introducing a new sheaf or postulating a comparison. -/
private def originalOpenCartesian_targetIso :
    ((Scheme.Modules.pushforward f).obj
      (SheafOfModules.unit X.ringCatSheaf)).restrict j ≅
    (Scheme.Modules.pushforward f').obj
      (SheafOfModules.unit U.ringCatSheaf) := by
  haveI := originalOpenCartesian_sourceMap_isIso f f' i j H
  exact asIso ((Scheme.Modules.restrictFunctor j).map
      ((Scheme.Modules.pushforward f).map (structureSheafMap i))) ≪≫
    (Scheme.Modules.restrictFunctor j).mapIso
      ((Scheme.Modules.pushforwardComp i f).app
        (SheafOfModules.unit U.ringCatSheaf)) ≪≫
    (Scheme.Modules.restrictFunctor j).mapIso
      ((Scheme.Modules.pushforwardCongr H.w.symm).app
        (SheafOfModules.unit U.ringCatSheaf)) ≪≫
    originalOpenCartesianRestrict_targetIso f' j

/-- The constructed target isomorphism respects the actual structure maps.
Composition of scheme maps and the actual open counit supply the square. -/
private theorem originalOpenCartesian_structure :
    (Scheme.Modules.restrictFunctor j).map (structureSheafMap f) ≫
      (originalOpenCartesian_targetIso f f' i j H).hom =
    (Scheme.Modules.restrictUnitIso j).hom ≫ structureSheafMap f' := by
  let Rj := Scheme.Modules.restrictFunctor j
  let c := (Scheme.Modules.pushforwardComp i f).app
    (SheafOfModules.unit U.ringCatSheaf)
  let q := (Scheme.Modules.pushforwardCongr H.w.symm).app
    (SheafOfModules.unit U.ringCatSheaf)
  let t := originalOpenCartesianRestrict_targetIso f' j
  change Rj.map (structureSheafMap f) ≫
      (Rj.map ((Scheme.Modules.pushforward f).map (structureSheafMap i)) ≫
        Rj.map c.hom ≫ Rj.map q.hom ≫ t.hom) = _
  calc
    _ = Rj.map (structureSheafMap (i ≫ f)) ≫ Rj.map q.hom ≫ t.hom := by
      rw [originalStructureSheafMap_comp]
      simp only [Functor.map_comp, Category.assoc, c] <;> rfl
    _ = Rj.map (structureSheafMap (f' ≫ j)) ≫ t.hom := by
      rw [← Category.assoc, ← Rj.map_comp]
      change Rj.map (structureSheafMap (i ≫ f) ≫
        (Scheme.Modules.pushforwardCongr H.w.symm).hom.app
          (SheafOfModules.unit U.ringCatSheaf)) ≫ t.hom = _
      rw [originalOpenCartesian_structureSheafMap_congr H.w.symm]
    _ = _ := originalOpenCartesianRestrict_structure f' j

/-- Restriction of the actual immersion kernel, with the actual structure
map square as its only input beyond preservation of categorical kernels. -/
private def originalOpenCartesian_immersionIso :
    (immersionIdealSheaf f).restrict j ≅ immersionIdealSheaf f' :=
  originalRestrictKernelIso j (structureSheafMap f) ≪≫
    kernel.mapIso
      ((Scheme.Modules.restrictFunctor j).map (structureSheafMap f))
      (structureSheafMap f') (Scheme.Modules.restrictUnitIso j)
      (originalOpenCartesian_targetIso f f' i j H)
      (originalOpenCartesian_structure f f' i j H)

private theorem originalOpenCartesian_immersionIso_inclusion :
    (originalOpenCartesian_immersionIso f f' i j H).hom ≫
      immersionIdealInclusion f' =
    (Scheme.Modules.restrictFunctor j).map (immersionIdealInclusion f) ≫
      (Scheme.Modules.restrictUnitIso j).hom := by
  haveI := originalRestriction_preservesFiniteLimits j
  simp only [originalOpenCartesian_immersionIso, Iso.trans_hom,
    immersionIdealInclusion, Category.assoc, kernel.mapIso_hom,
    kernel.map, kernel.lift_ι]
  rw [← Category.assoc]
  simp only [originalRestrictKernelIso, PreservesKernel.iso_hom,
    kernelComparison_comp_ι]

/-- The actual closed ideal module restricts to the actual cartesian
closed-immersion ideal module. Closedness of the base change is derived. -/
def originalOpenCartesianIdealIso [IsClosedImmersion f] :
    (f.ker.toModules).restrict j ≅ f'.ker.toModules := by
  haveI : IsClosedImmersion f' := MorphismProperty.of_isPullback H.flip inferInstance
  exact (Scheme.Modules.restrictFunctor j).mapIso
      (originalClosedImmersion_idealModulesIso f).symm ≪≫
    originalOpenCartesian_immersionIso f f' i j H ≪≫
    originalClosedImmersion_idealModulesIso f'

/-- The constructed isomorphism preserves the literal original ideal
inclusions, with the actual restriction-unit isomorphism on the right. -/
theorem originalOpenCartesianIdealIso_inclusion [IsClosedImmersion f] :
    (originalOpenCartesianIdealIso f f' i j H).hom ≫ f'.ker.toModulesι =
      (Scheme.Modules.restrictFunctor j).map f.ker.toModulesι ≫
        (Scheme.Modules.restrictUnitIso j).hom := by
  haveI : IsClosedImmersion f' := MorphismProperty.of_isPullback H.flip inferInstance
  simp only [originalOpenCartesianIdealIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [originalClosedIdealIso_inclusion, originalOpenCartesian_immersionIso_inclusion,
    ← Category.assoc, ← Functor.map_comp, originalClosedIdealIso_inv_inclusion]

end ArithCoh.Archimedean.ThetaFamily
