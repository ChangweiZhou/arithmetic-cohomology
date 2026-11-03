import RequestProject.Archimedean.AffineModuleSectionComparison

/-! The underlying section map of the canonical original affine coordinate
isomorphism is the literal restriction along equality of its open sets. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.Archimedean
universe u
variable {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)

theorem originalAffineSectionsLinearIso_hom_value
    (s : Γ((M.restrict U.ι).restrict hU.isoSpec.inv, ⊤)) :
    (originalAffineSectionsLinearIso M U hU).hom s =
      M.presheaf.map (eqToHom
        (show U = U.ι ''ᵁ (hU.isoSpec.inv ''ᵁ ⊤) by simp)).op s := by
  have ht : (⊤ : U.toScheme.Opens) = hU.isoSpec.inv ''ᵁ ⊤ := by simp
  change M.presheaf.map (eqToHom U.ι_image_top.symm).op
    ((M.restrict U.ι).presheaf.map (eqToHom ht).op s) = _
  rw [Scheme.Modules.restrict_map]
  change (M.presheaf.map (U.ι.opensFunctor.map (eqToHom ht)).op ≫
    M.presheaf.map (eqToHom U.ι_image_top.symm).op) s = _
  rw [← Functor.map_comp]
  congr 1

end ArithCoh.Archimedean
