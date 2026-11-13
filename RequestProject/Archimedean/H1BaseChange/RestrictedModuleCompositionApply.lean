import RequestProject.Archimedean.H1BaseChange.ModuleSectionApplication
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange
universe u

theorem restrictedModuleComposition_apply {B A : CommRingCat.{u}} (φ : B ⟶ A)
    {M₀ M₁ : ModuleCat.{u} B} {M₂ M₃ M₄ : ModuleCat.{u} A}
    (g : M₀ ⟶ M₁) (a : M₁ ⟶ (ModuleCat.restrictScalars φ.hom).obj M₂)
    (b : M₂ ⟶ M₃) (c : M₃ ⟶ M₄) (s : M₀) :
    (g ≫ a ≫ (ModuleCat.restrictScalars φ.hom).map (b ≫ c)) s =
      c (b (a (g s))) := rfl

end ArithCoh.Archimedean.H1BaseChange
