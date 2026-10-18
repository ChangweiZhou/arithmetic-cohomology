import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackSectionsProjection
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange
universe u v

theorem moduleHomChain_apply {R : Type u} [Ring R]
    {M₀ M₁ M₂ M₃ M₄ : ModuleCat.{v} R}
    (g₀ : M₀ ⟶ M₁) (g₁ : M₁ ⟶ M₂) (g₂ : M₂ ⟶ M₃) (g₃ : M₃ ⟶ M₄)
    (t : M₀) :
    (g₀ ≫ g₁ ≫ g₂ ≫ g₃) t = g₃ (g₂ (g₁ (g₀ t))) := rfl

theorem moduleSpecΓFunctor_map_apply {R : CommRingCat.{u}}
    {M N : (Spec R).Modules} (q : M ⟶ N) (s : Γ(M, ⊤)) :
    (moduleSpecΓFunctor (R := R)).map q s = q.app ⊤ s := rfl

end ArithCoh.Archimedean.H1BaseChange
