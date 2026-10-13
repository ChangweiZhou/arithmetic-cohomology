import RequestProject.Archimedean.OriginalStructureSheafComposition
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Exact original composite ideal restriction and its literal inclusion square. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean

/-- A chain of ACTUAL scheme morphisms produces the
canonical global map from the ideal sheaf of the
composite to pushforward of the ideal of its first leg.
This is categorical SHEAF data, not a family of
independent quotient sections. -/
noncomputable def originalCompositeIdealToIncidencePushforward
    {B D T : Scheme.{0}} (j : B ⟶ D) (i : D ⟶ T) :
    immersionIdealSheaf (j ≫ i) ⟶
      (Scheme.Modules.pushforward i).obj (immersionIdealSheaf j) := by
  let F := Scheme.Modules.pushforward i
  let ψ := structureSheafMap j
  let h := (Scheme.Modules.pushforwardComp j i).app
      (SheafOfModules.unit B.ringCatSheaf)
  let w : immersionIdealSheaf (j ≫ i) ⟶
      F.obj (SheafOfModules.unit D.ringCatSheaf) :=
    kernel.ι (structureSheafMap (j ≫ i)) ≫ structureSheafMap i
  have hw : w ≫ F.map ψ = 0 := by
    have hz : w ≫ F.map ψ ≫ h.hom = 0 := by
      change (kernel.ι (structureSheafMap (j ≫ i)) ≫
          structureSheafMap i) ≫
        F.map ψ ≫ h.hom = 0
      simp only [Category.assoc]
      have hc : structureSheafMap (j ≫ i) =
          structureSheafMap i ≫ F.map ψ ≫ h.hom :=
        originalStructureSheafMap_comp j i
      exact (congrArg (fun t => kernel.ι (structureSheafMap (j ≫ i)) ≫ t)
        hc).symm.trans (kernel.condition (structureSheafMap (j ≫ i)))
    apply (cancel_mono h.hom).mp
    exact hz
  exact kernel.lift (F.map ψ) w hw ≫
    (PreservesKernel.iso F ψ).inv


/-- The CATEGORICAL original composite ideal restriction
is characterized by the actual ambient restriction map,
at every open of the original target T.

This is the missing global map-level comparison, not a
formal equality of chosen basis coordinates. -/
theorem originalCompositeIdealToIncidencePushforward_comp_inclusion
    {B D T : Scheme.{0}} (j : B ⟶ D) (i : D ⟶ T) :
    originalCompositeIdealToIncidencePushforward j i ≫
      (Scheme.Modules.pushforward i).map (immersionIdealInclusion j) =
    immersionIdealInclusion (j ≫ i) ≫ structureSheafMap i := by
  let F := Scheme.Modules.pushforward i
  let ψ := structureSheafMap j
  let h := (Scheme.Modules.pushforwardComp j i).app
    (SheafOfModules.unit B.ringCatSheaf)
  let w : immersionIdealSheaf (j ≫ i) ⟶
      F.obj (SheafOfModules.unit D.ringCatSheaf) :=
    immersionIdealInclusion (j ≫ i) ≫ structureSheafMap i
  have hw : w ≫ F.map ψ = 0 := by
    have hz : w ≫ F.map ψ ≫ h.hom = 0 := by
      dsimp only [w, immersionIdealInclusion]
      simp only [Category.assoc]
      have hc : structureSheafMap (j ≫ i) =
          structureSheafMap i ≫ F.map ψ ≫ h.hom :=
        originalStructureSheafMap_comp j i
      exact (congrArg (fun t => kernel.ι (structureSheafMap (j ≫ i)) ≫ t)
        hc).symm.trans (kernel.condition (structureSheafMap (j ≫ i)))
    apply (cancel_mono h.hom).mp
    exact hz
  change (kernel.lift (F.map ψ) w hw ≫
      (PreservesKernel.iso F ψ).inv) ≫
        F.map (kernel.ι ψ) = w
  rw [Category.assoc, PreservesKernel.iso_inv_ι, kernel.lift_ι]


end ArithCoh.Archimedean
