import RequestProject.Archimedean.ThetaFamily.MovingDivisorSupportedSerre

/-! The actual logarithmic coefficient multiplied by the constructed cutoff
 derivative is a global compact chart test. Its support avoids both poles. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Set Metric TopologicalSpace
open ArithCoh.Curves
open scoped ContDiff Topology Distributions
namespace ArithCoh.Archimedean.ThetaFamily
open ChosenChartProduct
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local instance supportedCoefficientPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The genuine normalized logarithm is analytic on the separated annulus. -/
theorem movingDivisorLogCocycle_analyticOnNhd (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    {q : ℂ} (hq : ‖q‖ < r / 4) :
    AnalyticOnNhd ℂ (divisorLogCocycle q)
      ((chosenMovingDisk C σ hSmooth p r hr hsub).movingPointAnnulus C σ hSmooth) := by
  let D := chosenMovingDisk C σ hSmooth p r hr hsub
  have hq' : q ∈ ball D.center (D.radius / 4) := by
    simpa only [D, chosenMovingDisk, mem_ball, dist_zero_right] using hq
  have h := (D.movingPointLogTransition_analyticOnNhd C σ hSmooth hq').div_const
    (c := (2 : ℂ) * Real.pi * Complex.I)
  simpa only [D, chosenMovingDisk, AbelChartDisk.movingPointLogTransition,
    AbelChartDisk.movingPointTransition, sub_zero, divisorLogCocycle] using h

/-- A compact test on the original canonical-unit chart, with the literal
coefficient (dbar rho) log(h)/(2 pi i). Smoothness is proved using the annular
support; no extension of a singular logarithmic primitive is used. -/
def movingDivisorSupportedCoefficient (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    (q : ℂ) (hq : ‖q‖ < r / 4) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
      (complexFibreCanonicalUnitFrameChart C σ p), ℂ) := by
  let D := chosenMovingDisk C σ hSmooth p r hr hsub
  let Ω : Opens ℂ := ⟨D.movingPointAnnulus C σ hSmooth,
    D.movingPointAnnulus_isOpen C σ hSmooth⟩
  let β : 𝓓(Ω, ℂ) :=
    ⟨movingDivisorCutoffDbar r hr, (movingDivisorCutoffDbar r hr).contDiff,
      (movingDivisorCutoffDbar r hr).hasCompactSupport, by
        intro z hz
        have h := movingDivisorCutoffDbarSupport_subset_annulus r hr hz
        exact ⟨by simpa only [D, chosenMovingDisk, sub_zero] using h.1,
          by simpa only [D, chosenMovingDisk, mem_ball, dist_zero_right] using h.2⟩⟩
  have hlog : ContDiffOn ℝ ∞ (divisorLogCocycle q) Ω :=
    ((movingDivisorLogCocycle_analyticOnNhd C σ hSmooth p r hr hsub hq).contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  let t := chartSmoothMultiplierTest (divisorLogCocycle q) hlog β
  exact ⟨t, t.contDiff, t.hasCompactSupport, fun _ hz => D.subordinate (t.tsupport_subset hz).2⟩

/-- The chosen test has the same literal coefficient used in the checked
oriented Serre integral. -/
theorem movingDivisorSupportedCoefficient_apply (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    (q : ℂ) (hq : ‖q‖ < r / 4) (z : ℂ) :
    movingDivisorSupportedCoefficient C σ hSmooth p r hr hsub q hq z =
      movingDivisorCutoffDbar r hr z * divisorLogCocycle q z := by
  change divisorLogCocycle q z * movingDivisorCutoffDbar r hr z = _
  exact mul_comm _ _

/-- Its actual support stays within the constructed derivative support. -/
theorem movingDivisorSupportedCoefficient_support (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    (q : ℂ) (hq : ‖q‖ < r / 4) :
    tsupport (movingDivisorSupportedCoefficient C σ hSmooth p r hr hsub q hq) ⊆
      movingDivisorCutoffDbarSupport r hr := by
  exact tsupport_mul_subset_right

end ArithCoh.Archimedean.ThetaFamily
