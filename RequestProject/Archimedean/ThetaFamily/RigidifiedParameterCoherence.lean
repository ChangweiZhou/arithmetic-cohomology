import RequestProject.Archimedean.ThetaFamily.SectionSquareCoherence

noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.ThetaFamily
variable {X₀ X₁ X₂ S₀ S₁ S₂ : Scheme.{0}}

/-- Identity pullback identifies the specified rigidified pair, preserving
its exact base-point trivialization. -/
def pullbackRigidifiedLine_identity (z : S₀ ⟶ X₀) (L : RigidifiedLine z) :
    RigidifiedIso (pullbackRigidifiedLine (𝟙 X₀) (𝟙 S₀) z z (by simp) L) L where
  iso := (Scheme.Modules.pullbackId X₀).app L.sheaf
  compatible := by
    change (Scheme.Modules.pullback z).map ((Scheme.Modules.pullbackId X₀).hom.app L.sheaf) ≫
      L.trivialization.hom =
      (sectionPullbackSquare (𝟙 X₀) (𝟙 S₀) z z (by simp)).hom.app L.sheaf ≫
        (Scheme.Modules.pullback (𝟙 S₀)).map L.trivialization.hom ≫
          (pullbackUnitIso (𝟙 S₀)).hom
    rw [pullbackUnit_identity]
    rw [(Scheme.Modules.pullbackId S₀).hom.naturality]
    rw [← Category.assoc, sectionPullbackSquare_id]
    rfl

/-- Successive parameter pullback and composite parameter pullback identify
by the original pullback composition, and this isomorphism preserves the
constructed trivialization. No independent re-rigidification is used. -/
def pullbackRigidifiedLine_composition
    (f₁ : X₁ ⟶ X₀) (f₂ : X₂ ⟶ X₁) (g₁ : S₁ ⟶ S₀) (g₂ : S₂ ⟶ S₁)
    (z₀ : S₀ ⟶ X₀) (z₁ : S₁ ⟶ X₁) (z₂ : S₂ ⟶ X₂)
    (h₁ : z₁ ≫ f₁ = g₁ ≫ z₀) (h₂ : z₂ ≫ f₂ = g₂ ≫ z₁)
    (h₁₂ : z₂ ≫ (f₂ ≫ f₁) = (g₂ ≫ g₁) ≫ z₀)
    (L : RigidifiedLine z₀) :
    RigidifiedIso
      (pullbackRigidifiedLine f₂ g₂ z₁ z₂ h₂ (pullbackRigidifiedLine f₁ g₁ z₀ z₁ h₁ L))
      (pullbackRigidifiedLine (f₂ ≫ f₁) (g₂ ≫ g₁) z₀ z₂ h₁₂ L) where
  iso := (Scheme.Modules.pullbackComp f₂ f₁).app L.sheaf
  compatible := by
    change (Scheme.Modules.pullback z₂).map ((Scheme.Modules.pullbackComp f₂ f₁).hom.app L.sheaf) ≫
      ((sectionPullbackSquare (f₂ ≫ f₁) (g₂ ≫ g₁) z₀ z₂ h₁₂).hom.app L.sheaf ≫
        (Scheme.Modules.pullback (g₂ ≫ g₁)).map L.trivialization.hom ≫
          (pullbackUnitIso (g₂ ≫ g₁)).hom) = _
    rw [← Category.assoc, sectionPullbackSquare_comp f₁ f₂ g₁ g₂ z₀ z₁ z₂ h₁ h₂ h₁₂]
    have hn := (Scheme.Modules.pullbackComp g₂ g₁).hom.naturality L.trivialization.hom
    simp only [Functor.comp_map] at hn
    simp only [Category.assoc]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp g₂ g₁).hom.app _) _ _, ← hn]
    simp only [Category.assoc]
    rw [originalPullbackUnitIso_comp]
    simp only [pullbackRigidifiedLine, Iso.trans_hom, NatTrans.comp_app,
      Functor.mapIso_hom, Functor.map_comp, Category.assoc]
    rfl

end ArithCoh.Archimedean.ThetaFamily
