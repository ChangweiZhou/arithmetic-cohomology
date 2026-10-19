import RequestProject.Archimedean.ThetaFamily.OriginalClosedIdealInclusion
import RequestProject.Archimedean.OriginalStructureSheafComposition
import RequestProject.RelativeCanonical.PullbackUnit

/-!
# The actual closed ideal map in a commutative square

The map is constructed from the pulled original inclusion by the actual
pullback adjunction and categorical kernel. Its normalization is the
literal inclusion square. This forward map is the one whose local
invertibility is checked in the ordered graph fibre comparison; no kernel
preservation or ideal comparison is supplied.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily

private theorem closedIdealStructureMap_congr {X Y : Scheme.{0}}
    {f g : X ⟶ Y} (h : f = g) :
    structureSheafMap f ≫ (Scheme.Modules.pushforwardCongr h).hom.app
      (SheafOfModules.unit X.ringCatSheaf) = structureSheafMap g := by
  subst g
  apply Scheme.Modules.hom_ext
  intro W
  change (Scheme.Modules.Hom.app (structureSheafMap f) W) ≫
      (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).map
        (𝟙 (Opposite.op (f ⁻¹ᵁ W))) =
    Scheme.Modules.Hom.app (structureSheafMap f) W
  have hm := CategoryTheory.Functor.map_id
    (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf))
    (Opposite.op (f ⁻¹ᵁ W))
  exact (congrArg (fun t => Scheme.Modules.Hom.app (structureSheafMap f) W ≫ t)
    hm).trans (Category.comp_id _)

private theorem closedIdealPullbackUnit_mate {X Y : Scheme.{0}} (j : X ⟶ Y) :
    (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv
      (SheafOfModules.unit Y.ringCatSheaf)
      (SheafOfModules.unit X.ringCatSheaf)
      (pullbackUnitIso j).hom = structureSheafMap j :=
  SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    j.toRingCatSheafHom

variable {P X B Y : Scheme.{0}}
  (q : P ⟶ X) (b : P ⟶ B) (j : X ⟶ Y) (s : B ⟶ Y)
  [IsClosedImmersion s] [IsClosedImmersion q]
  (h : q ≫ j = b ≫ s)

include h in
private theorem originalClosedIdealPullback_comp_zero :
    (Scheme.Modules.pullback j).map s.ker.toModulesι ≫
      (pullbackUnitIso j).hom ≫ structureSheafMap q = 0 := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction j
  apply (adj.homEquiv s.ker.toModules
    ((Scheme.Modules.pushforward q).obj
      (SheafOfModules.unit P.ringCatSheaf))).injective
  rw [← Category.assoc, adj.homEquiv_naturality_right,
    adj.homEquiv_naturality_left, closedIdealPullbackUnit_mate]
  have hz : adj.homEquiv s.ker.toModules
      ((Scheme.Modules.pushforward q).obj
        (SheafOfModules.unit P.ringCatSheaf)) 0 = 0 := by
    rw [adj.homEquiv_unit, Functor.map_zero, comp_zero]
  rw [hz]
  let c := (Scheme.Modules.pushforwardComp q j).app
    (SheafOfModules.unit P.ringCatSheaf)
  let e := (Scheme.Modules.pushforwardCongr h).app
    (SheafOfModules.unit P.ringCatSheaf)
  apply (cancel_mono (c.hom ≫ e.hom)).1
  have hs : s.ker.toModulesι ≫ structureSheafMap s = 0 := by
    rw [← originalClosedIdealIso_inv_inclusion s, Category.assoc,
      immersionIdealInclusion_comp, comp_zero]
  have hc : structureSheafMap j ≫
      (Scheme.Modules.pushforward j).map (structureSheafMap q) ≫ c.hom =
        structureSheafMap (q ≫ j) := (originalStructureSheafMap_comp q j).symm
  have he : structureSheafMap (q ≫ j) ≫ e.hom =
      structureSheafMap (b ≫ s) := closedIdealStructureMap_congr h
  simp only [zero_comp, Category.assoc]
  calc
    _ = s.ker.toModulesι ≫
        (structureSheafMap j ≫
          (Scheme.Modules.pushforward j).map (structureSheafMap q) ≫ c.hom) ≫
        e.hom := by simp only [Category.assoc]
    _ = s.ker.toModulesι ≫ structureSheafMap (q ≫ j) ≫ e.hom := by rw [hc]
    _ = s.ker.toModulesι ≫ structureSheafMap (b ≫ s) := by rw [he]
    _ = 0 := by
      rw [originalStructureSheafMap_comp b s, ← Category.assoc,
        ← Category.assoc, hs, zero_comp, zero_comp]

/-- The original pulled ideal maps to the original closed ideal by the
actual kernel lift; no flatness or comparison is a premise. -/
def originalClosedIdealPullbackMap :
    (Scheme.Modules.pullback j).obj s.ker.toModules ⟶ q.ker.toModules :=
  kernel.lift (structureSheafMap q)
      ((Scheme.Modules.pullback j).map s.ker.toModulesι ≫
        (pullbackUnitIso j).hom)
      (by simpa only [Category.assoc] using
        originalClosedIdealPullback_comp_zero q b j s h) ≫
    (originalClosedImmersion_idealModulesIso q).hom

/-- The literal inclusion normalization used by both local comparisons. -/
theorem originalClosedIdealPullbackMap_inclusion :
    originalClosedIdealPullbackMap q b j s h ≫ q.ker.toModulesι =
      (Scheme.Modules.pullback j).map s.ker.toModulesι ≫
        (pullbackUnitIso j).hom := by
  rw [originalClosedIdealPullbackMap, Category.assoc,
    originalClosedIdealIso_inclusion]
  exact kernel.lift_ι _ _ _

end ArithCoh.Archimedean.ThetaFamily
