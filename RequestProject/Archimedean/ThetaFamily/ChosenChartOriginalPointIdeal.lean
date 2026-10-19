import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalSliceMaps
import RequestProject.Archimedean.ThetaFamily.OriginalClosedIdealInclusion
import RequestProject.Archimedean.OpenModuleKernelComparison
import RequestProject.Archimedean.OriginalStructureSheafComposition
import RequestProject.ClosedImmersion.OpenRestriction

/-!
# The original complex-fibre point ideal on the actual chosen affine chart

The global point is the actual complex-rational point obtained from the
chosen affine-chart point. Its ideal is on `complexFibre C σ`. The comparison
below restricts this original ideal along the actual `fromSpec` open
immersion and identifies it with the actual evaluation-point ideal.

The restriction comparison is derived from preservation of kernels, the
original structure-sheaf composition, and the actual restriction counit.
Its inclusion triangle uses the original ideal inclusions and restriction
unit. No ideal comparison or frame normalization is supplied as a premise.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily

/-- The restriction counit on the actual structure map is the actual
restriction unit isomorphism. This is precisely `appIso_hom` on each open. -/
private theorem originalPointRestrict_unit {Y Z : Scheme.{0}}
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
private def originalPointRestrict_targetIso {X Y Z : Scheme.{0}}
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

private theorem originalPointRestrict_structure {X Y Z : Scheme.{0}}
    (g : X ⟶ Y) (j : Y ⟶ Z) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).map (structureSheafMap (g ≫ j)) ≫
        (originalPointRestrict_targetIso g j).hom =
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
  rw [hc, hn, ← Category.assoc, originalPointRestrict_unit]

/-- The categorical kernel restriction comparison, used below for the
actual chosen-chart point and no independently supplied comparison. -/
private def originalPointRestrict_immersionIso {X Y Z : Scheme.{0}}
    (g : X ⟶ Y) (j : Y ⟶ Z) [IsOpenImmersion j] :
    (immersionIdealSheaf (g ≫ j)).restrict j ≅ immersionIdealSheaf g :=
  originalRestrictKernelIso j (structureSheafMap (g ≫ j)) ≪≫
    kernel.mapIso
      ((Scheme.Modules.restrictFunctor j).map (structureSheafMap (g ≫ j)))
      (structureSheafMap g) (Scheme.Modules.restrictUnitIso j)
      (originalPointRestrict_targetIso g j) (originalPointRestrict_structure g j)

private theorem originalPointRestrict_immersionIso_inclusion {X Y Z : Scheme.{0}}
    (g : X ⟶ Y) (j : Y ⟶ Z) [IsOpenImmersion j] :
    (originalPointRestrict_immersionIso g j).hom ≫ immersionIdealInclusion g =
      (Scheme.Modules.restrictFunctor j).map (immersionIdealInclusion (g ≫ j)) ≫
        (Scheme.Modules.restrictUnitIso j).hom := by
  haveI := originalRestriction_preservesFiniteLimits j
  simp only [originalPointRestrict_immersionIso, Iso.trans_hom,
    immersionIdealInclusion, Category.assoc, kernel.mapIso_hom,
    kernel.map, kernel.lift_ι]
  rw [← Category.assoc]
  simp only [originalRestrictKernelIso, PreservesKernel.iso_hom,
    kernelComparison_comp_ι]

/-- The closed-ideal-data version, transported only by an equality of the
actual scheme maps. The comparison of sheaves is constructed here. -/
private def originalPointRestrict_closedIso {X Y Z : Scheme.{0}}
    (g : X ⟶ Y) (j : Y ⟶ Z) [IsOpenImmersion j]
    (q : X ⟶ Z) (h : g ≫ j = q) [IsClosedImmersion g] [IsClosedImmersion q] :
    (q.ker.toModules).restrict j ≅ g.ker.toModules := by
  subst q
  exact (Scheme.Modules.restrictFunctor j).mapIso
      (originalClosedImmersion_idealModulesIso (g ≫ j)).symm ≪≫
    originalPointRestrict_immersionIso g j ≪≫
    originalClosedImmersion_idealModulesIso g

private theorem originalPointRestrict_closedIso_inclusion {X Y Z : Scheme.{0}}
    (g : X ⟶ Y) (j : Y ⟶ Z) [IsOpenImmersion j]
    (q : X ⟶ Z) (h : g ≫ j = q) [IsClosedImmersion g] [IsClosedImmersion q] :
    (originalPointRestrict_closedIso g j q h).hom ≫ g.ker.toModulesι =
      (Scheme.Modules.restrictFunctor j).map q.ker.toModulesι ≫
        (Scheme.Modules.restrictUnitIso j).hom := by
  subst q
  simp only [originalPointRestrict_closedIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [originalClosedIdealIso_inclusion, originalPointRestrict_immersionIso_inclusion,
    ← Category.assoc, ← Functor.map_comp, originalClosedIdealIso_inv_inclusion]

namespace ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p

/-- The original global complex-fibre point of the chosen affine-chart point.
Its value is a morphism into `complexFibre C σ`, not into `C.X`. -/
def originalChartPoint (a : ℂ) : ComplexRationalPoint C σ :=
  ComplexFibreAffinePoint.toComplexRationalPoint C σ (d).affineOpen
    ((d).chart.symm a)

theorem originalChartPoint_val (a : ℂ) :
    (originalChartPoint C σ hSmooth p a).val =
      ((d).chart.symm a).val ≫ (d).affineOpen.ι := rfl

/-- The actual evaluation map followed by the actual affine open immersion
is exactly the original global point. The scalar origin is unchanged. -/
theorem evaluationSpec_fromSpec (a : ℂ) :
    evaluationSpec C σ hSmooth p a ≫ (d).isAffineOpen.fromSpec =
      ((d).chart.symm a).val ≫ (d).affineOpen.ι := by
  change Spec.map (affinePointSectionHom (d).isAffineOpen
      ((d).chart.symm a).val) ≫ (d).isAffineOpen.fromSpec = _
  rw [spec_affinePointSectionHom]
  simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc]

/-- Closedness follows from this actual point being a section of the
original complex-fibre structure morphism. It is not an additional premise. -/
theorem originalChartPoint_isClosedImmersion (a : ℂ) :
    IsClosedImmersion (originalChartPoint C σ hSmooth p a).val := by
  exact AlgebraicGeometry.isClosedImmersion_of_comp_eq_id
    (complexFibreMap C σ) (originalChartPoint C σ hSmooth p a).val
    (originalChartPoint C σ hSmooth p a).property

/-- The actual original point ideal, restricted to the chosen affine Spec,
is the ideal of the actual evaluation point. -/
def originalPointIdealChartIso (a : ℂ) :
    ((originalChartPoint C σ hSmooth p a).val.ker.toModules).restrict
        (d).isAffineOpen.fromSpec ≅
      (evaluationSpec C σ hSmooth p a).ker.toModules := by
  haveI := originalChartPoint_isClosedImmersion C σ hSmooth p a
  haveI := evaluationSpec_isClosedImmersion C σ hSmooth p a
  exact originalPointRestrict_closedIso (evaluationSpec C σ hSmooth p a)
    (d).isAffineOpen.fromSpec (originalChartPoint C σ hSmooth p a).val
    (evaluationSpec_fromSpec C σ hSmooth p a)

/-- The comparison carries the original global point-ideal inclusion to the
original evaluation-ideal inclusion, through the actual restriction unit. -/
theorem originalPointIdealChartIso_inclusion (a : ℂ) :
    (originalPointIdealChartIso C σ hSmooth p a).hom ≫
        (evaluationSpec C σ hSmooth p a).ker.toModulesι =
      (Scheme.Modules.restrictFunctor (d).isAffineOpen.fromSpec).map
          (originalChartPoint C σ hSmooth p a).val.ker.toModulesι ≫
        (Scheme.Modules.restrictUnitIso (d).isAffineOpen.fromSpec).hom := by
  haveI := originalChartPoint_isClosedImmersion C σ hSmooth p a
  haveI := evaluationSpec_isClosedImmersion C σ hSmooth p a
  exact originalPointRestrict_closedIso_inclusion (evaluationSpec C σ hSmooth p a)
    (d).isAffineOpen.fromSpec (originalChartPoint C σ hSmooth p a).val
    (evaluationSpec_fromSpec C σ hSmooth p a)

end ChosenChartProduct
end ArithCoh.Archimedean.ThetaFamily
