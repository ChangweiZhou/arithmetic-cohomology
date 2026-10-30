import FaltingsRRActualGlobalOmegaAdjPointFibre
import FaltingsRRActualCartierCotangentCoordinate
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
section SameOriginalLift
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
  (D : AdjunctionChart C σ hSmooth c)
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
  (hD : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤ D.dom)
  (hc : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤
    cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
  (a : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth c)
  (ha : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g =
    Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) a)
  (rp : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve σ
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g))

/-- The literal dt coefficient occurring in SAME global-e/J identity is
exactly the analytic derivative of SAME original arithmetic ambient lift.
The section is not replaced by an unrelated local defining equation. -/
theorem actualOriginalDifferential_point_deriv (z : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth c
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)
      (hc.trans (cotangentFrameDom_le C.toProjectiveFlatRelativeCurve σ hSmooth c)) a ha rp).target)
    (r : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,D.V)) :
    originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)
      ((complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth c
        (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)
        (hc.trans (cotangentFrameDom_le C.toProjectiveFlatRelativeCurve σ hSmooth c)) a ha rp).symm z)
      ((cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).e _ hc
        (originalDifferential C σ hSmooth D g hD r)) =
    deriv (fun w => complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve σ hSmooth c
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)
      (hc.trans (cotangentFrameDom_le C.toProjectiveFlatRelativeCurve σ hSmooth c)) a ha rp w
      (ambientToFibre C σ D.V
        (hD.trans (D.dom_le.trans ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g))) r)) z := by
  have h := actualPrincipalCotangentCoordinate_D C.toProjectiveFlatRelativeCurve σ hSmooth c
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)
    (hc.trans (cotangentFrameDom_le C.toProjectiveFlatRelativeCurve σ hSmooth c)) a ha rp hc z hz
    (ambientToFibre C σ D.V
      (hD.trans (D.dom_le.trans ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g))) r)
  rw [complexFibrePrincipalChartEvaluationAlgHom_apply] at h
  exact h
end SameOriginalLift

end ArithCoh.Faltings.RiemannRochConstruction
