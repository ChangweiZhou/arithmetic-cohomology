import RequestProject.Archimedean.ThetaFamily.RigidifiedPairPullback
import RequestProject.Archimedean.ThetaFamily.PullbackArrowCoherence

noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.ThetaFamily
attribute [reassoc] pullbackComposition_assoc

variable {W X Y Z : Scheme.{0}}

@[reassoc] theorem pullbackComposition_assoc_inv_right (f : W ⟶ X) (g : X ⟶ Y)
    (h : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackComp f (g ≫ h)).hom.app M ≫
      (Scheme.Modules.pullbackComp (f ≫ g) h).inv.app M =
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g h).inv.app M) ≫
      (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj M) := by
  apply (cancel_epi ((Scheme.Modules.pullback f).map
    ((Scheme.Modules.pullbackComp g h).hom.app M))).mp
  rw [← Category.assoc, ← pullbackComposition_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [← Category.assoc, ← Functor.map_comp]
  simp

variable {X₀ X₁ X₂ S₀ S₁ S₂ : Scheme.{0}}

/-- The canonical section square respects composition of the actual parameter
squares, including the pullback composition maps on both sides. -/
theorem sectionPullbackSquare_comp (f₁ : X₁ ⟶ X₀) (f₂ : X₂ ⟶ X₁)
    (g₁ : S₁ ⟶ S₀) (g₂ : S₂ ⟶ S₁)
    (z₀ : S₀ ⟶ X₀) (z₁ : S₁ ⟶ X₁) (z₂ : S₂ ⟶ X₂)
    (h₁ : z₁ ≫ f₁ = g₁ ≫ z₀) (h₂ : z₂ ≫ f₂ = g₂ ≫ z₁)
    (h₁₂ : z₂ ≫ (f₂ ≫ f₁) = (g₂ ≫ g₁) ≫ z₀) (M : X₀.Modules) :
    (Scheme.Modules.pullback z₂).map ((Scheme.Modules.pullbackComp f₂ f₁).hom.app M) ≫
      (sectionPullbackSquare (f₂ ≫ f₁) (g₂ ≫ g₁) z₀ z₂ h₁₂).hom.app M =
    (sectionPullbackSquare f₂ g₂ z₁ z₂ h₂).hom.app ((Scheme.Modules.pullback f₁).obj M) ≫
      (Scheme.Modules.pullback g₂).map ((sectionPullbackSquare f₁ g₁ z₀ z₁ h₁).hom.app M) ≫
      (Scheme.Modules.pullbackComp g₂ g₁).hom.app ((Scheme.Modules.pullback z₀).obj M) := by
  let ha := congrArg (fun k => k ≫ f₁) h₂
  let hb := congrArg (fun k => g₂ ≫ k) h₁
  have he : h₁₂ = ha.trans hb := Subsingleton.elim _ _
  rw [he]
  simp only [sectionPullbackSquare, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Functor.map_comp, Category.assoc]
  rw [← pullbackComposition_assoc_assoc]
  rw [← pullbackCongr_trans_assoc ha hb]
  rw [← pullbackComposition_congr_left_assoc h₂ f₁ M]
  rw [pullbackComposition_assoc_inv_assoc g₂ z₁ f₁ M]
  rw [← pullbackComposition_congr_right_assoc g₂ h₁ M]
  rw [pullbackComposition_assoc_inv_right]

/-- The canonical section square respects the identity parameter diagram. -/
theorem sectionPullbackSquare_id (z : S₀ ⟶ X₀)
    (h : z ≫ 𝟙 X₀ = 𝟙 S₀ ≫ z) (M : X₀.Modules) :
    (sectionPullbackSquare (𝟙 X₀) (𝟙 S₀) z z h).hom.app M ≫
      (Scheme.Modules.pullbackId S₀).hom.app ((Scheme.Modules.pullback z).obj M) =
    (Scheme.Modules.pullback z).map ((Scheme.Modules.pullbackId X₀).hom.app M) := by
  simp only [sectionPullbackSquare, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
  rw [pullbackComposition_id_right]
  rw [← pullbackComposition_id_left z M]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have he : (Scheme.Modules.pullbackCongr h).hom.app M = 𝟙 _ := by
    rfl
  rw [he, Category.comp_id]

end ArithCoh.Archimedean.ThetaFamily
