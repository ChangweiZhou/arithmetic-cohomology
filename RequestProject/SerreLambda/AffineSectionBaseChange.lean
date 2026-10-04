module

public import RequestProject.SerreLambda.ExtSheafCoefficientRestriction
public import RequestProject.SerreLambda.ExtAffineChartRestriction

/-! Actual section base change is the scalar-extension adjoint of the literal
presheaf restriction. It is defined independently of coefficient frames. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.SerreLambda

variable {Y : Scheme.{0}} (M : Y.Modules) {U V : Y.Opens} (h : V ≤ U)

/-- The actual tensor-section comparison, prior to any frame identification. -/
def actualSectionBaseChange :
    (ModuleCat.extendScalars (Y.presheaf.map (homOfLE h).op).hom).obj
        (ModuleCat.of Γ(Y, U) Γ(M, U)) ⟶
      ModuleCat.of Γ(Y, V) Γ(M, V) :=
  affineCoefficientLinearization (Y.presheaf.map (homOfLE h).op)
    (actualSectionRestriction M h)

/-- Its adjunction unit is exactly the original presheaf restriction. -/
theorem actualSectionBaseChange_unit :
    (ModuleCat.extendRestrictScalarsAdj (Y.presheaf.map (homOfLE h).op).hom).unit.app
        (ModuleCat.of Γ(Y, U) Γ(M, U)) ≫
      (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom).map
        (actualSectionBaseChange M h) = actualSectionRestriction M h :=
  affineCoefficientLinearization_unit _ _

/-- Evaluation on the tensor generator is the actual restriction of s. -/
theorem actualSectionBaseChange_one_tmul (s : Γ(M, U)) :
    actualSectionBaseChange M h
        ((1 : Γ(Y, V)) ⊗ₜ[Γ(Y, U), (Y.presheaf.map (homOfLE h).op).hom] s) =
      M.presheaf.map (homOfLE h).op s := by
  have hu := ConcreteCategory.congr_hom (actualSectionBaseChange_unit M h) s
  rw [ModuleCat.comp_apply, ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at hu
  exact hu

/-- The actual tensor-section comparison commutes with every original sheaf
morphism, hence with all S3B differentials and their augmentation. -/
theorem actualSectionBaseChange_naturality {M' : Y.Modules} (f : M ⟶ M') :
    (ModuleCat.extendScalars (Y.presheaf.map (homOfLE h).op).hom).map
        (f.val.app (op U)) ≫ actualSectionBaseChange M' h =
      actualSectionBaseChange M h ≫ f.val.app (op V) := by
  apply affineCoefficientLinearization_square
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE h).op).symm s

end ArithCoh.SerreLambda
