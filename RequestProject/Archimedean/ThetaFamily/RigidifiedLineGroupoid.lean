import RequestProject.Archimedean.ThetaFamily.RigidifiedParameterCoherence
import Mathlib.CategoryTheory.Groupoid

/-! The genuine groupoid of rigidified line sheaves and its pullback functors.
This retains all compatible isomorphisms; it asserts neither representability
nor absence of automorphisms. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.ThetaFamily
variable {X S X' S' : Scheme.{0}}

@[ext] theorem RigidifiedIso.ext {z : S ⟶ X} {L M : RigidifiedLine z}
    {e f : RigidifiedIso L M} (h : e.iso.hom = f.iso.hom) : e = f := by
  cases e with | mk ei he =>
    cases f with | mk fi hf =>
      have hI : ei = fi := Iso.ext h
      subst fi
      rfl

instance rigidifiedLineGroupoid (z : S ⟶ X) : Groupoid (RigidifiedLine z) where
  Hom := RigidifiedIso
  id := RigidifiedIso.refl
  comp := RigidifiedIso.trans
  inv := RigidifiedIso.symm
  id_comp := by intros; apply RigidifiedIso.ext; simp [RigidifiedIso.refl, RigidifiedIso.trans]
  comp_id := by intros; apply RigidifiedIso.ext; simp [RigidifiedIso.refl, RigidifiedIso.trans]
  assoc := by intros; apply RigidifiedIso.ext; simp [RigidifiedIso.trans, Category.assoc]
  inv_comp := by intros; apply RigidifiedIso.ext; simp [RigidifiedIso.trans, RigidifiedIso.symm, RigidifiedIso.refl]
  comp_inv := by intros; apply RigidifiedIso.ext; simp [RigidifiedIso.trans, RigidifiedIso.symm, RigidifiedIso.refl]

/-- Actual parameter pullback on the groupoid of specified rigidified pairs. -/
def rigidifiedPullbackFunctor (f : X' ⟶ X) (g : S' ⟶ S)
    (z : S ⟶ X) (z' : S' ⟶ X') (h : z' ≫ f = g ≫ z) :
    RigidifiedLine z ⥤ RigidifiedLine z' where
  obj := pullbackRigidifiedLine f g z z' h
  map := pullbackRigidifiedIso f g z z' h
  map_id := by
    intro L
    apply RigidifiedIso.ext
    change (Scheme.Modules.pullback f).map (𝟙 L.sheaf) = 𝟙 _
    exact (Scheme.Modules.pullback f).map_id L.sheaf
  map_comp := by
    intro L M N e e'
    apply RigidifiedIso.ext
    change (Scheme.Modules.pullback f).map (e.iso.hom ≫ e'.iso.hom) =
      (Scheme.Modules.pullback f).map e.iso.hom ≫ (Scheme.Modules.pullback f).map e'.iso.hom
    exact (Scheme.Modules.pullback f).map_comp _ _

/-- Identity comparison as a natural isomorphism of the actual groupoid action. -/
def rigidifiedPullbackFunctor_identity (z : S ⟶ X) :
    rigidifiedPullbackFunctor (𝟙 X) (𝟙 S) z z (by simp) ≅ 𝟭 (RigidifiedLine z) :=
  NatIso.ofComponents (fun L => asIso (pullbackRigidifiedLine_identity z L)) (by
    intro L M e
    apply RigidifiedIso.ext
    exact (Scheme.Modules.pullbackId X).hom.naturality e.iso.hom)

variable {X₀ X₁ X₂ S₀ S₁ S₂ : Scheme.{0}}

/-- Composition comparison preserves the actual chosen trivializations and is
natural in every trivialization-preserving sheaf isomorphism. -/
def rigidifiedPullbackFunctor_composition
    (f₁ : X₁ ⟶ X₀) (f₂ : X₂ ⟶ X₁) (g₁ : S₁ ⟶ S₀) (g₂ : S₂ ⟶ S₁)
    (z₀ : S₀ ⟶ X₀) (z₁ : S₁ ⟶ X₁) (z₂ : S₂ ⟶ X₂)
    (h₁ : z₁ ≫ f₁ = g₁ ≫ z₀) (h₂ : z₂ ≫ f₂ = g₂ ≫ z₁)
    (h₁₂ : z₂ ≫ (f₂ ≫ f₁) = (g₂ ≫ g₁) ≫ z₀) :
    rigidifiedPullbackFunctor f₁ g₁ z₀ z₁ h₁ ⋙ rigidifiedPullbackFunctor f₂ g₂ z₁ z₂ h₂ ≅
      rigidifiedPullbackFunctor (f₂ ≫ f₁) (g₂ ≫ g₁) z₀ z₂ h₁₂ :=
  NatIso.ofComponents (fun L => asIso
    (pullbackRigidifiedLine_composition f₁ f₂ g₁ g₂ z₀ z₁ z₂ h₁ h₂ h₁₂ L)) (by
      intro L M e
      apply RigidifiedIso.ext
      exact (Scheme.Modules.pullbackComp f₂ f₁).hom.naturality e.iso.hom)

end ArithCoh.Archimedean.ThetaFamily
