import RequestProject.Jorgenson.OmegaAdjKaehler.OriginalIsoJacobian
import RequestProject.Jorgenson.OmegaAdjKaehler.CoordinateFrameTransition
import RequestProject.Jorgenson.OmegaAdjKaehler.PointDerivationCross

/-! The actual global map satisfies the quotient-first Jacobian formula
on original arithmetic ambient lifts, before taking residues or norms. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance basicJacobianNormalizationAlgebra (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) :
    Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W

/-- Actual basic-open producer: the adjunction derivation is constructed from
the original arithmetic equations, not supplied as a normalization premise. -/
theorem omegaAdjKaehlerIso_jacobian_generator_basic
    {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
    (D : AdjunctionChart C σ hSmooth c)
    (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, fibreOpen C σ D.V))
    (hD : ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g) ≤ D.dom) (hc : ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g) ≤ cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
    (r : Γ(space (𝓞 K) C.dimension, D.V)) :
    ambientToFibre C σ D.V
      (hD.trans (D.dom_le.trans ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g)))
      (ambientJacobian C D.j D.a D.hj D.ha r) •
      ((omegaAdjKaehlerIso C σ hSmooth).hom.app ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g)
        (((fibreFrame C.toProjectiveFlatRelativeCurve σ (omegaAdjFrame C D.j D.a)).e
          ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g) (hD.trans D.dom_le_omega)).symm 1)) =
    coordinateDifferentialSectionsEquiv C.toProjectiveFlatRelativeCurve σ ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g) ((fibreOpen_isAffine C σ D.V D.hV).basicOpen g)
      (KaehlerDifferential.D ℂ _ (ambientToFibre C σ D.V
        (hD.trans (D.dom_le.trans ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g))) r)) := by
  obtain ⟨δ, hδ⟩ := exists_isAdjunctionDerivation C σ D.j D.a D.hV D.hj D.ha g
  exact omegaAdjKaehlerIso_jacobian_generator C σ hSmooth D _
    ((fibreOpen_isAffine C σ D.V D.hV).basicOpen g) hD hc δ hδ r

end ArithCoh.Jorgenson.OmegaAdjKaehler
