import RequestProject.Archimedean.AffineOpenSectionAlgebraIso

/-! Literal structural-section coordinates for the canonical affine chart. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.Archimedean
universe u
variable {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U)

theorem originalAffineSectionsRingEquiv_value
    (a : Γ(X, hU.fromSpec ''ᵁ ⊤)) :
    affineOpenSectionsRingEquiv hU.fromSpec a =
      X.presheaf.map (eqToHom
        (show U = hU.fromSpec ''ᵁ ⊤ by simp)).op a := by
  have he : U = hU.fromSpec ''ᵁ ⊤ := by simp
  have hm :
      (homOfLE le_top : hU.fromSpec ⁻¹ᵁ (hU.fromSpec ''ᵁ ⊤) ⟶ ⊤).op ≫
        (eqToHom (hU.fromSpec.preimage_image_eq ⊤).symm).op =
        𝟙 (op (⊤ : (Spec Γ(X, U)).Opens)) := Subsingleton.elim _ _
  have h : (hU.fromSpec.appIso ⊤).hom ≫ (Scheme.ΓSpecIso Γ(X, U)).hom =
      X.presheaf.map (eqToHom he).op := by
    rw [Scheme.Hom.appIso_hom, hU.fromSpec_app_of_le _ he.le]
    simp only [Category.assoc, ← Functor.map_comp_assoc]
    rw [hm, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id] <;> rfl
  exact ConcreteCategory.congr_hom h a

end ArithCoh.Archimedean
