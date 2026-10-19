import RequestProject.Archimedean.ThetaFamily.MovingDivisorSupportedSerre
import RequestProject.Archimedean.ThetaFamily.LocalAbelPrimitives

/-! The supported oriented logarithmic integral is the actual normalized Abel
primitive. The later receiver must identify this integral with the original
moving-line Dolbeault class; that attachment is not asserted here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Set Metric MeasureTheory
open ArithCoh.Curves
namespace ArithCoh.Archimedean.ThetaFamily
open ChosenChartProduct

/-- The literal integral is zero at the central divisor parameter. -/
theorem movingDivisorSerreIntegral_center (r : ℝ) (hr : 0 < r) (f : ℂ → ℂ) :
    movingDivisorSerreIntegral r hr f 0 = 0 := by
  unfold movingDivisorSerreIntegral
  have hc (z : ℂ) : divisorLogCocycle 0 z = 0 := by
    by_cases hz : z = 0
    · simp [divisorLogCocycle, hz]
    · exact divisorLogCocycle_center hz
  simp only [hc, mul_zero, zero_mul, integral_zero]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local instance movingSerrePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The positive divisor orientation yields the proved local path-integral
primitive, with no primitive equality supplied as an assumption. -/
theorem movingDivisorSerreIntegral_eq_localAbelPrimitive
    (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    (η : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    {q : ℂ} (hq : ‖q‖ < r / 4) :
    movingDivisorSerreIntegral r hr
      (η.val (complexFibreCanonicalUnitFrameChart C σ p)) q =
    holomorphicFormLocalPrimitive C σ hSmooth η
      (complexFibreCanonicalUnitFrameChart C σ p) 0 q := by
  let i := complexFibreCanonicalUnitFrameChart C σ p
  have hB : ball (0 : ℂ) r ⊆
      (complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) i).target := by
    rw [canonicalMovingChart_target C σ hSmooth p]
    exact hsub
  have hAn : AnalyticOnNhd ℂ (η.val i) (movingDivisorCutoffOpen r) :=
    (η.property.1 i).mono hB
  have hquarter : ball (0 : ℂ) (r / 4) ⊆ ball (0 : ℂ) r :=
    ball_subset_ball (by linarith)
  have hd (z : ℂ) (hz : z ∈ ball (0 : ℂ) (r / 4)) :
      HasDerivAt (movingDivisorSerreIntegral r hr (η.val i)) (η.val i z) z :=
    movingDivisorSerreIntegral_hasDerivAt C σ hSmooth p r hr hsub hAn
      (by simpa only [mem_ball, dist_zero_right] using hz)
  have hp (z : ℂ) (hz : z ∈ ball (0 : ℂ) (r / 4)) :
      HasDerivAt (holomorphicFormLocalPrimitive C σ hSmooth η i 0) (η.val i z) z :=
    holomorphicFormLocalPrimitive_hasDerivAt C σ hSmooth η i hB (hquarter hz)
  have he := isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) (r / 4)).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hp z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv.trans (hp z hz).deriv.symm)
    (mem_ball_self (by linarith : 0 < r / 4))
    (show movingDivisorSerreIntegral r hr (η.val i) 0 =
      holomorphicFormLocalPrimitive C σ hSmooth η i 0 0 by
        rw [movingDivisorSerreIntegral_center, holomorphicFormLocalPrimitive_center])
  exact he (by simpa only [mem_ball, dist_zero_right] using hq)

end ArithCoh.Archimedean.ThetaFamily
