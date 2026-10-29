import RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre

/-! The SAME actual Cartier differential coefficient used by global e is
the analytic derivative in the retained principal chart. Immediate metric
consumer: substitute the genuine Green pole coefficient,not a free weight. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (c : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth c).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth c)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (hc : W ≤ cotangentFrameDom C σ hSmooth c)

local instance actualCartierDerivativeSectionAlgebra : Algebra ℂ Γ(complexFibre C σ,W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- Actual sheaf cotangent coordinate of D(b),evaluated by SAME genuine
principal-chart point,is the analytic derivative of SAME original section. -/
theorem actualPrincipalCotangentCoordinate_D
    (z : ℂ) (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth c W i a hW r).target)
    (b : ComplexFibreOpenSectionRing C σ W) :
    complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth c W i a hW r z
      ((cotangentFrame C σ hSmooth c).e W hc
        (coordinateDifferentialSectionsEquiv C σ W
          (by rw [hW]; exact (complexFibreChosenChart C σ hSmooth c).isAffineOpen.basicOpen a)
          (KaehlerDifferential.D ℂ _ b))) =
      deriv (fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth c W i a hW r w b) z := by
  letI : Algebra ℂ Γ(complexFibre C σ,W) := affineSectionAlgebra (complexFibreMap C σ) W
  letI := complexFibrePrincipalChartPointModule C σ hSmooth c W i a hW r z
  let hWa : IsAffineOpen W := by
    rw [hW]
    exact (complexFibreChosenChart C σ hSmooth c).isAffineOpen.basicOpen a
  let B := coordinateDifferentialBasis C σ hSmooth c W hWa hc
  let L := complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth c W i a hW r z hz
  have hs := congrArg L (B.sum_repr (KaehlerDifferential.D ℂ _ b))
  simp only [Fin.sum_univ_one] at hs
  rw [show B 0 = _ from coordinateDifferentialBasis_apply C σ hSmooth c W hWa hc,
    LinearMap.map_smul] at hs
  change complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth c W i a hW r z
      (B.repr (KaehlerDifferential.D ℂ _ b) 0) *
      complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth c W i a hW r z hz
        (KaehlerDifferential.D ℂ _
          (affineSectionRestriction (hc.trans (cotangentFrameDom_le C σ hSmooth c))
            (complexFibreChosenChart C σ hSmooth c).coordinate)) =
      complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth c W i a hW r z hz
        (KaehlerDifferential.D ℂ _ b) at hs
  rw [complexFibrePrincipalChartKaehlerEvaluation_coordinate,
    complexFibrePrincipalChartKaehlerEvaluation_D,mul_one] at hs
  rw [show B.repr (KaehlerDifferential.D ℂ _ b) 0 = _ from
    coordinateDifferentialBasis_repr C σ hSmooth c W hWa hc _] at hs
  exact hs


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
