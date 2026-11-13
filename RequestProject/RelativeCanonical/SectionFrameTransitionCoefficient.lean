import RequestProject.RelativeCanonical.SectionFrameRestrictionFormula

/-! Actual generating sections determine the literal local transition.
Source preparation only until its bounded first check. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (F : X.Modules) (U : X.Opens)
  (s₁ s₂ : Γ(F, U)) (h₁ : Scheme.Modules.IsFrameOn s₁ U)
  (h₂ : Scheme.Modules.IsFrameOn s₂ U)

/-- The coefficient of the actual sheaf-frame transition is precisely the
original section multiplier, restricted by the original structure presheaf. -/
theorem sectionFrameRestriction_transition_coefficient
    (u : Γ(X, U)) (hu : s₂ = u • s₁) (V : U.toScheme.Opens) :
    ((sectionFrameRestrictionUnitIso F U s₂ h₂).inv ≫
        (sectionFrameRestrictionUnitIso F U s₁ h₁).hom).val.app (op V)
          (1 : Γ(U.toScheme, V)) =
      (U.ι.appIso V).hom
        (X.presheaf.map (homOfLE (U.ι_image_le V)).op u) := by
  let e₁ := sectionFrameRestrictionUnitIso F U s₁ h₁
  let e₂ := sectionFrameRestrictionUnitIso F U s₂ h₂
  let uV : Γ(U.toScheme, V) := (U.ι.appIso V).hom
    (X.presheaf.map (homOfLE (U.ι_image_le V)).op u)
  have hmul : e₂.inv.val.app (op V) (1 : Γ(U.toScheme, V)) =
      e₁.inv.val.app (op V) uV := by
    dsimp only [e₁, e₂, uV]
    rw [sectionFrameRestrictionUnitIso_inv_apply,
      sectionFrameRestrictionUnitIso_inv_apply]
    change ((U.ι.appIso V).inv (1 : Γ(U.toScheme, V))) •
        F.presheaf.map (homOfLE (U.ι_image_le V)).op s₂ =
      ((U.ι.appIso V).inv ((U.ι.appIso V).hom
        (X.presheaf.map (homOfLE (U.ι_image_le V)).op u))) •
        F.presheaf.map (homOfLE (U.ι_image_le V)).op s₁
    rw [map_one, one_smul, hu]
    refine (F.val.map_smul (homOfLE (U.ι_image_le V)).op u s₁).trans ?_
    congr 1
    exact (ConcreteCategory.congr_hom (U.ι.appIso V).hom_inv_id
      (X.presheaf.map (homOfLE (U.ι_image_le V)).op u)).symm
  have hi : e₁.hom.val.app (op V) (e₁.inv.val.app (op V) uV) = uV :=
    congrArg (fun f : SheafOfModules.unit U.toScheme.ringCatSheaf ⟶
      SheafOfModules.unit U.toScheme.ringCatSheaf => f.val.app (op V) uV)
      e₁.inv_hom_id
  exact (congrArg (e₁.hom.val.app (op V)) hmul).trans hi

end ArithCoh.RelativeCanonical
