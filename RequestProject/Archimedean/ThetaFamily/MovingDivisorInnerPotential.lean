import RequestProject.Archimedean.ThetaFamily.MovingDivisorSupportedCoefficient
import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance

/-!
# The actual inner logarithmic potential of the moving divisor

The literal potential `(rho - 1) c`
is locally zero near the closed half-radius disk. On the remaining strict
annulus, the actual normalized logarithm is analytic. These two facts give
smoothness and the actual Wirtinger derivative on the whole inner disk,
including the half-radius circle and both possible logarithmic singularities.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Metric Filter TopologicalSpace
open ArithCoh.Curves
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.ThetaFamily

open ChosenChartProduct

/-- The literal inner potential, using the constructed cutoff and the actual
normalized moving-divisor logarithm. -/
def movingDivisorInnerPotential (r : ℝ) (hr : 0 < r) (q z : ℂ) : ℂ :=
  (movingDivisorCutoff r hr z - 1) * divisorLogCocycle q z

/-- The closed inner disk has a neighborhood on which the potential vanishes;
no regularity of the logarithm is needed in this neighborhood. -/
theorem movingDivisorInnerPotential_eq_zero_nhds (r : ℝ) (hr : 0 < r) (q : ℂ) :
    ∀ᶠ z in 𝓝ˢ (closedBall (0 : ℂ) (r / 2)),
      movingDivisorInnerPotential r hr q z = 0 := by
  exact (movingDivisorCutoff_eq_one_nhds r hr).mono fun z hz => by
    simp only [movingDivisorInnerPotential, hz, sub_self, zero_mul]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local instance innerPotentialPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Smoothness across the apparent logarithmic singularities is supplied by
the constructed plateau; outside it, use the actual analytic logarithm. -/
theorem movingDivisorInnerPotential_contDiffOn (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    {q : ℂ} (hq : ‖q‖ < r / 4) :
    ContDiffOn ℝ ∞ (movingDivisorInnerPotential r hr q) (ball (0 : ℂ) r) := by
  intro z hz
  by_cases hzin : ‖z‖ ≤ r / 2
  · have he : movingDivisorInnerPotential r hr q =ᶠ[𝓝 z] (fun _ => 0) :=
      (movingDivisorInnerPotential_eq_zero_nhds r hr q).filter_mono
        (nhds_le_nhdsSet (by
          simpa only [mem_closedBall, dist_zero_right] using hzin))
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  · have hzann : z ∈
        (chosenMovingDisk C σ hSmooth p r hr hsub).movingPointAnnulus C σ hSmooth := by
      refine ⟨?_, ?_⟩
      · simpa only [chosenMovingDisk, sub_zero] using lt_of_not_ge hzin
      · simpa only [chosenMovingDisk] using hz
    have hlog : AnalyticAt ℂ (divisorLogCocycle q) z :=
      movingDivisorLogCocycle_analyticOnNhd C σ hSmooth p r hr hsub hq z hzann
    have hρ : ContDiffAt ℝ ∞ (fun w : ℂ => movingDivisorCutoff r hr w - 1) z :=
      (movingDivisorCutoff_contDiff r hr).contDiffAt.sub contDiffAt_const
    exact (hρ.mul ((hlog.contDiffAt (n := ∞)).restrict_scalars ℝ)).contDiffWithinAt

/-- The actual local Wirtinger derivative is exactly the coefficient already
used to construct the supported global form. There is no supplied primitive
or derivative premise. -/
theorem movingDivisorInnerPotential_localDbar (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    {q : ℂ} (hq : ‖q‖ < r / 4) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    localDbar (movingDivisorInnerPotential r hr q) z =
      movingDivisorCutoffDbar r hr z * divisorLogCocycle q z := by
  by_cases hzin : ‖z‖ ≤ r / 2
  · have he : movingDivisorInnerPotential r hr q =ᶠ[𝓝 z] (fun _ => 0) :=
      (movingDivisorInnerPotential_eq_zero_nhds r hr q).filter_mono
        (nhds_le_nhdsSet (by
          simpa only [mem_closedBall, dist_zero_right] using hzin))
    have hderiv : fderiv ℝ (movingDivisorInnerPotential r hr q) z =
        fderiv ℝ (fun _ : ℂ => (0 : ℂ)) z := he.fderiv_eq
    rw [movingDivisorCutoffDbar_eq_zero_of_norm_le r hr hzin, zero_mul]
    change dbarCoefficient (fderiv ℝ (movingDivisorInnerPotential r hr q) z) = 0
    rw [hderiv, fderiv_const_apply]
    exact map_zero dbarCoefficient
  · have hzann : z ∈
        (chosenMovingDisk C σ hSmooth p r hr hsub).movingPointAnnulus C σ hSmooth := by
      refine ⟨?_, ?_⟩
      · simpa only [chosenMovingDisk, sub_zero] using lt_of_not_ge hzin
      · simpa only [chosenMovingDisk] using hz
    have hlog : AnalyticAt ℂ (divisorLogCocycle q) z :=
      movingDivisorLogCocycle_analyticOnNhd C σ hSmooth p r hr hsub hq z hzann
    have hρ : DifferentiableAt ℝ
        (fun w : ℂ => movingDivisorCutoff r hr w - 1) z :=
      ((movingDivisorCutoff_contDiff r hr).differentiable (by simp) z).sub_const 1
    change localDbar (fun w =>
      (movingDivisorCutoff r hr w - 1) * divisorLogCocycle q w) z = _
    rw [localDbar_mul_of_hasDerivAt hρ hlog.differentiableAt.hasDerivAt]
    simp only [movingDivisorCutoffDbar_apply, localDbar, fderiv_sub_const]

end ArithCoh.Archimedean.ThetaFamily
