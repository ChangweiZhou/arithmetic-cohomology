import RequestProject.Jorgenson.OmegaAdjKaehler.AmbientPointExtension
import RequestProject.Jorgenson.OmegaAdjKaehler.PointDerivationCross

/-! Detection of an actual fibre point tangent by original ambient coordinates. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Archimedean.AffineSchemePoint
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V)
  (g : FibreSectionRing C σ V)
  (q : AffineSchemePoint (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g))
local instance evaluationComplexAlgebra : Algebra ℂ (PrincipalSectionRing C σ V g) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g)
/-- Evaluation on original ambient sections is exactly pullback and
evaluation at the same actual complex-fibre point. -/
theorem ambientPointEvaluation_apply (r : AmbientSectionRing C V) :
    ambientPointEvaluation C σ V hV g q r =
      pointSectionAlgHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
        _ ((fibreOpen_isAffine C σ V hV).basicOpen g) q
        (ambientToFibre C σ V ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) r) := by
  change pointSectionAlgHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    _ (fibreOpen_isAffine C σ V hV)
    (mapOfLE (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) q)
    ((complexFibreι C.toProjectiveFlatRelativeCurve σ).app (curveOpen C V) (C.embedding.app V r)) = _
  rw [pointSectionAlgHom_restrict]
  rfl

end ArithCoh.Jorgenson.OmegaAdjKaehler
