import RequestProject.Archimedean.ThetaFamily.OriginalFramedInclusion

/-! Restriction of the original divisor inclusion in its specified section frame. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.ThetaFamily
variable {X : Scheme.{0}} {M : X.Modules}

def originalRestrictedInclusion (j : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (U : X.Opens) : M.restrict U.ι ⟶ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  (Scheme.Modules.restrictFunctor U.ι).map j ≫
    (Scheme.Modules.restrictUnitIso U.ι).hom

/-- The restricted frame's inclusion is the original equation, with the
actual open-immersion ring isomorphism retained. -/
theorem originalRestrictedInclusion_frame
    (j : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (U : X.Opens) (s : Γ(M, U)) (hs : Scheme.Modules.IsFrameOn s U)
    (V : U.toScheme.Opens) :
    (originalRestrictedInclusion j U).app V
      ((sectionFrameRestrictionUnitIso M U s hs).inv.app V
        (1 : Γ(U.toScheme, V))) =
      (U.ι.appIso V).hom
        (X.presheaf.map (homOfLE (U.ι_image_le V)).op (j.app U s)) := by
  have he := sectionFrameRestrictionUnitIso_inv_apply M U s hs V
    (1 : Γ(U.toScheme, V))
  change (sectionFrameRestrictionUnitIso M U s hs).inv.app V
    (1 : Γ(U.toScheme, V)) = ((U.ι.appIso V).inv (1 : Γ(U.toScheme, V))) •
      M.presheaf.map (homOfLE (U.ι_image_le V)).op s at he
  have h1 : (U.ι.appIso V).inv (1 : Γ(U.toScheme, V)) =
      (1 : Γ(X, U.ι ''ᵁ V)) := (U.ι.appIso V).inv.hom.map_one
  rw [h1, one_smul] at he
  rw [he]
  change (U.ι.appIso V).hom
    (j.app (U.ι ''ᵁ V) (M.presheaf.map (homOfLE (U.ι_image_le V)).op s)) = _
  congr 1
  exact ConcreteCategory.congr_hom
    (j.mapPresheaf.naturality (homOfLE (U.ι_image_le V)).op) s

end ArithCoh.Archimedean.ThetaFamily
