import RequestProject.Archimedean.ThetaFamily.SupportedChartOneForm
import RequestProject.Archimedean.ThetaFamily.MovingDivisorSupportedCoefficient

/-! The supported logarithmic coefficient produces an actual global smooth
unit-line (0,1)-form on the original complex fibre. Its identification as the
logarithmic class of the original global divisor line is a separate attachment. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Set Metric
open ArithCoh.Curves
namespace ArithCoh.Archimedean.ThetaFamily
open ChosenChartProduct
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local instance movingGlobalFormPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The actual global form, constructed by the genuine one-form sheaf gluing. -/
def movingDivisorGlobalForm (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    (q : ℂ) (hq : ‖q‖ < r / 4) :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) ⊤ :=
  supportedChartOneForm C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
    (complexFibreCanonicalUnitFrameChart C σ p)
    (movingDivisorSupportedCoefficient C σ hSmooth p r hr hsub q hq)

/-- The original zero-extended coefficient is literally the normalized
logarithm times the constructed cutoff derivative, on the whole plane. -/
theorem movingDivisorGlobalForm_coefficient (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    (q : ℂ) (hq : ‖q‖ < r / 4) (z : ℂ) :
    complexFibreOriginalFormCoefficient C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)
      (movingDivisorGlobalForm C σ hSmooth p r hr hsub q hq)
      (complexFibreCanonicalUnitFrameChart C σ p) z =
    movingDivisorCutoffDbar r hr z * divisorLogCocycle q z := by
  exact (supportedChartOneForm_originalCoefficient_self C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C σ p)
    (movingDivisorSupportedCoefficient C σ hSmooth p r hr hsub q hq) z).trans
      (movingDivisorSupportedCoefficient_apply C σ hSmooth p r hr hsub q hq z)

end ArithCoh.Archimedean.ThetaFamily
