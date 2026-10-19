import RequestProject.Archimedean.ThetaFamily.MovingDivisorInnerPotential
import RequestProject.Archimedean.ThetaFamily.MovingDivisorGlobalForm

/-!
# The literal outer logarithmic coefficient

The coefficient `rho * c` is smooth
on the exterior of the closed half-radius disk. It is not asserted to be a
compact test on that exterior: its values need not vanish at the inner
boundary. Compact support of `rho` is used only at the outer chart boundary.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Metric Filter TopologicalSpace
open ArithCoh.Curves
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.ThetaFamily

open ChosenChartProduct

/-- The literal coefficient of the outer potential in the chosen unit frame. -/
def movingDivisorOuterPotential (r : ℝ) (hr : 0 < r) (q z : ℂ) : ℂ :=
  movingDivisorCutoff r hr z * divisorLogCocycle q z

/-- The two literal potentials have the original positive logarithmic jump. -/
theorem movingDivisorOuterPotential_sub_inner (r : ℝ) (hr : 0 < r) (q z : ℂ) :
    movingDivisorOuterPotential r hr q z - movingDivisorInnerPotential r hr q z =
      divisorLogCocycle q z := by
  unfold movingDivisorOuterPotential movingDivisorInnerPotential
  ring

/-- The cutoff's support, rather than an annular support claim, gives local
vanishing where extension across the original chart boundary is needed. -/
theorem movingDivisorOuterPotential_eq_zero_nhds_of_notMem_support
    (r : ℝ) (hr : 0 < r) (q : ℂ) {z : ℂ}
    (hz : z ∉ tsupport (movingDivisorCutoff r hr)) :
    movingDivisorOuterPotential r hr q =ᶠ[𝓝 z] (fun _ => 0) := by
  have he : (movingDivisorCutoff r hr : ℂ → ℂ) =ᶠ[𝓝 z] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hz
  exact he.mono fun w hw => by
    change movingDivisorCutoff r hr w = 0 at hw
    simp only [movingDivisorOuterPotential, hw, zero_mul]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local instance outerPotentialPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The actual logarithm is used only in its separated annulus; beyond the
cutoff disk the product is locally zero. -/
theorem movingDivisorOuterPotential_contDiffAt (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    {q : ℂ} (hq : ‖q‖ < r / 4) {z : ℂ} (hz : r / 2 < ‖z‖) :
    ContDiffAt ℝ ∞ (movingDivisorOuterPotential r hr q) z := by
  by_cases hzr : ‖z‖ < r
  · have hzann : z ∈
        (chosenMovingDisk C σ hSmooth p r hr hsub).movingPointAnnulus C σ hSmooth := by
      exact ⟨by simpa only [chosenMovingDisk, sub_zero] using hz,
        by simpa only [chosenMovingDisk, mem_ball, dist_zero_right] using hzr⟩
    have hlog : AnalyticAt ℂ (divisorLogCocycle q) z :=
      movingDivisorLogCocycle_analyticOnNhd C σ hSmooth p r hr hsub hq z hzann
    exact (movingDivisorCutoff_contDiff r hr).contDiffAt.mul
      ((hlog.contDiffAt (n := ∞)).restrict_scalars ℝ)
  · have hns : z ∉ tsupport (movingDivisorCutoff r hr) := by
      intro hs
      exact hzr ((mem_movingDivisorCutoffOpen r z).mp
        ((movingDivisorCutoff r hr).tsupport_subset hs))
    exact contDiffAt_const.congr_of_eventuallyEq
      (movingDivisorOuterPotential_eq_zero_nhds_of_notMem_support r hr q hns)

/-- On the full exterior, its actual dbar is the already constructed
logarithmic coefficient; outside the cutoff disk both sides vanish. -/
theorem movingDivisorOuterPotential_localDbar (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    {q : ℂ} (hq : ‖q‖ < r / 4) {z : ℂ} (hz : r / 2 < ‖z‖) :
    localDbar (movingDivisorOuterPotential r hr q) z =
      movingDivisorCutoffDbar r hr z * divisorLogCocycle q z := by
  by_cases hzr : ‖z‖ < r
  · have hzann : z ∈
        (chosenMovingDisk C σ hSmooth p r hr hsub).movingPointAnnulus C σ hSmooth := by
      exact ⟨by simpa only [chosenMovingDisk, sub_zero] using hz,
        by simpa only [chosenMovingDisk, mem_ball, dist_zero_right] using hzr⟩
    have hlog : AnalyticAt ℂ (divisorLogCocycle q) z :=
      movingDivisorLogCocycle_analyticOnNhd C σ hSmooth p r hr hsub hq z hzann
    exact localDbar_mul_of_hasDerivAt
      ((movingDivisorCutoff_contDiff r hr).differentiable (by simp) z)
      hlog.differentiableAt.hasDerivAt
  · have hns : z ∉ tsupport (movingDivisorCutoff r hr) := by
      intro hs
      exact hzr ((mem_movingDivisorCutoffOpen r z).mp
        ((movingDivisorCutoff r hr).tsupport_subset hs))
    rw [localDbar_eq_of_eventuallyEq
      (movingDivisorOuterPotential_eq_zero_nhds_of_notMem_support r hr q hns)]
    simp only [movingDivisorCutoffDbar_apply, localDbar,
      fderiv_const_apply, fderiv_of_notMem_tsupport ℝ hns, map_zero, zero_mul]

end ArithCoh.Archimedean.ThetaFamily
