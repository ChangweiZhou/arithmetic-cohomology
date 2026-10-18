import RequestProject.RelativeCanonical.CartierGeometricPointFrame
import RequestProject.RelativeCanonical.CartierEquationFrameChange
import RequestProject.RelativeCanonical.SectionFrameTransitionCoefficient
import RequestProject.RelativeCanonical.GeometricComplexPointFrameEvaluation

/-! The original Cartier equation's unit acts on the actual geometric fibre.
Source preparation only until its bounded check. No scalar transition is supplied.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (I : X.IdealSheafData) (U : X.affineOpens)
  (t₁ t₂ : Γ(X, U.1))
  (ht₁ : t₁ ∈ nonZeroDivisors Γ(X, U.1))
  (ht₂ : t₂ ∈ nonZeroDivisors Γ(X, U.1))
  (h₁ : I.ideal U = Ideal.span {t₁}) (h₂ : I.ideal U = Ideal.span {t₂})
  (p : Spec (CommRingCat.of ℂ) ⟶ X) (hp : Set.range p ⊆ (U.1 : Set X))

/-- Evaluation uses the original scheme maps, with the canonical restriction
and the produced point lift made explicit. -/
def cartierPointEquationEvaluation (u : Γ(X, U.1)) : ℂ :=
  (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    ((cartierPointLift U p hp).app ⊤ ((U.1.ι.appIso ⊤).hom
      (X.presheaf.map (homOfLE (U.1.ι_image_le ⊤)).op u)))

/-- The original ideal-fibre coordinates transform by the evaluation of the
literal equation multiplier. This includes the point on the divisor. -/
theorem cartierGeometricPointCoordinates_change
    (u : Γ(X, U.1)) (hu : t₂ = u * t₁)
    (v : GeometricComplexPointFibre I.toModules p) :
    cartierGeometricPointCoordinates I U t₁ ht₁ h₁ p hp v =
      cartierPointEquationEvaluation U p hp u *
        cartierGeometricPointCoordinates I U t₂ ht₂ h₂ p hp v := by
  have hsec := regularEquationSection_change I U t₁ t₂ h₁ h₂ u hu
  have hc := sectionFrameRestriction_transition_coefficient I.toModules U.1
    (I.regularEquationSection U t₁ h₁) (I.regularEquationSection U t₂ h₂)
    (I.isFrameOn_regularEquationSection U ht₁ h₁)
    (I.isFrameOn_regularEquationSection U ht₂ h₂) u hsec ⊤
  have h := geometricComplexPointFibreCoordinates_change_evaluation I.toModules p U.1
    (cartierPointLift U p hp) (cartierPointLift_fac U p hp)
    (cartierRestrictionUnitIso I U t₁ ht₁ h₁)
    (cartierRestrictionUnitIso I U t₂ ht₂ h₂) v
  change cartierGeometricPointCoordinates I U t₁ ht₁ h₁ p hp v = _ at h
  change _ = (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    ((cartierPointLift U p hp).app ⊤ _) * _ at h
  rw [show ((cartierRestrictionUnitIso I U t₂ ht₂ h₂).inv ≫
      (cartierRestrictionUnitIso I U t₁ ht₁ h₁).hom).val.app (op ⊤) (1 : Γ(U.1.toScheme, ⊤)) = _ from hc] at h
  exact h

end ArithCoh.RelativeCanonical
