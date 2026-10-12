import RequestProject.RelativeCanonical.SectionFrameIso

/-! Literal section normalization for the actual restricted frame.
Source preparation only until the bounded first check. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (F : X.Modules) (U : X.Opens)
  (s : Γ(F, U)) (hs : Scheme.Modules.IsFrameOn s U)

/-- The original section, not an independently chosen basis, is the image
of the scalar coordinate on every open of the restricted scheme. -/
theorem sectionFrameRestrictionUnitIso_inv_apply
    (V : U.toScheme.Opens) (r : Γ(U.toScheme, V)) :
    (sectionFrameRestrictionUnitIso F U s hs).inv.val.app (op V) r =
      sectionFrameCoordinates F U s hs (U.ι ''ᵁ V) (U.ι_image_le V)
        ((U.ι.appIso V).inv r) := by
  simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
  rfl

end ArithCoh.RelativeCanonical
