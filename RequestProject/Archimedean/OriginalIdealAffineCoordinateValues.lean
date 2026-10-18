import RequestProject.Archimedean.OriginalIdealAffineUnit
import RequestProject.Archimedean.OriginalAffineSectionCoordinates

/-! The actual ideal's affine comparison has its literal original kernel
coordinate on every section, with only canonical open-set transport. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)
  [(immersionIdealSheaf i).IsQuasicoherent]
  (U : Y.Opens) (hU : IsAffineOpen U)

theorem originalIdealAffineTildeIso_section_value
    (s : Γ((immersionIdealSheaf i).restrict hU.fromSpec, ⊤)) :
    (originalIdealAffineTildeIso i U hU).hom.app ⊤ s =
      (tilde.isoTop (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))).hom
        ((originalIdealSectionsIso i U).hom
          ((immersionIdealSheaf i).presheaf.map
            (eqToHom (show U = hU.fromSpec ''ᵁ ⊤ by simp)).op s)) := by
  let I := immersionIdealSheaf i
  have he : U = hU.fromSpec ''ᵁ ⊤ := by simp
  have hd : U = U.ι ''ᵁ (hU.isoSpec.inv ''ᵁ ⊤) := by simp
  have hc :
      (originalAffineSectionsLinearIso I U hU).hom
        (((Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app I).hom.app ⊤ s) =
        I.presheaf.map (eqToHom he).op s := by
    rw [originalAffineSectionsLinearIso_hom_value, Iso.app_hom,
      Scheme.Modules.restrictFunctorComp_hom_app_app]
    change (I.presheaf.map (eqToHom
        (show U.ι ''ᵁ (hU.isoSpec.inv ''ᵁ ⊤) = hU.fromSpec ''ᵁ ⊤ by simp)).op ≫
      I.presheaf.map (eqToHom hd).op) s = _
    rw [← Functor.map_comp]
    congr 1
  have h := ConcreteCategory.congr_hom (originalIdealAffineTildeIso_top i U hU) s
  change (originalIdealAffineTildeIso i U hU).hom.app ⊤ s =
    (tilde.isoTop (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))).hom
      ((originalIdealSectionsIso i U).hom
        ((originalAffineSectionsLinearIso I U hU).hom
          (((Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app I).hom.app ⊤ s))) at h
  rw [hc] at h
  exact h

end ArithCoh.Archimedean
