module

public import RequestProject.RelativeCanonical.ConormalSheaf

@[expose] public section

/-! Original structure-sheaf composition, extracted from the incoming incidence map source. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean

/-- Structure maps on ACTUAL sheaves compose exactly as
the corresponding scheme morphisms, with the genuine
pushforward-composition natural isomorphism. -/
theorem originalStructureSheafMap_comp
    {B D T : Scheme.{0}} (j : B ⟶ D) (i : D ⟶ T) :
    structureSheafMap (j ≫ i) =
      structureSheafMap i ≫
        (Scheme.Modules.pushforward i).map (structureSheafMap j) ≫
        (Scheme.Modules.pushforwardComp j i).hom.app
          (SheafOfModules.unit B.ringCatSheaf) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext r
  rfl

end ArithCoh.Archimedean
