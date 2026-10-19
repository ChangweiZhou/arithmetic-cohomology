import RequestProject.Archimedean.ThetaFamily.MovingDivisorOuterPotential

/-!
# Joint regularity of the original moving-divisor logarithmic potentials

These are the existing logarithm and the existing constructed cutoff potentials.
The parameter and curve variables are treated jointly on the fixed product
opens needed by the original divisor-family realization. The plateau removes
the logarithmic singularities uniformly in the parameter; no regularity at a
pole is assumed. The parameter dependence is complex analytic.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Metric Filter TopologicalSpace
open ArithCoh.Curves
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.ThetaFamily

open ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
  (r : ℝ) (hr : 0 < r)
  (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)

include hr hsub

/-- The same principal logarithm is jointly analytic on the separated product
neighborhood, not merely analytic separately in its two variables. -/
theorem divisorLogCocycle_analyticAt_joint {q z : ℂ}
    (hq : ‖q‖ < r / 4) (hz : r / 2 ≤ ‖z‖) :
    AnalyticAt ℂ (fun w : ℂ × ℂ => divisorLogCocycle w.1 w.2) (q, z) := by
  let D := chosenMovingDisk C σ hSmooth p r hr hsub
  have hq' : q ∈ ball D.center (D.radius / 4) := by
    simpa only [D, chosenMovingDisk, mem_ball, dist_zero_right] using hq
  have hz' : D.radius / 2 ≤ ‖z - D.center‖ := by
    simpa only [D, chosenMovingDisk, sub_zero] using hz
  have hs : (z - q) / z ∈ Complex.slitPlane := by
    simpa only [D, chosenMovingDisk, AbelChartDisk.movingPointTransition, sub_zero]
      using D.movingPointTransition_mem_slitPlane C σ hSmooth hq' hz'
  have hz0 : z ≠ 0 := norm_pos_iff.mp ((half_pos hr).trans_le hz)
  have ht : ContDiffAt ℂ ω (fun w : ℂ × ℂ => (w.2 - w.1) / w.2) (q, z) :=
    (contDiffAt_snd.sub contDiffAt_fst).div contDiffAt_snd hz0
  exact (((Complex.contDiffAt_log hs).comp (q, z) ht).div_const
    ((2 : ℂ) * Real.pi * Complex.I)).analyticAt

/-- The constructed plateau gives joint smoothness on the physical inner
product disk, including both poles and the half-radius boundary. -/
theorem movingDivisorInnerPotential_contDiffOn_joint :
    ContDiffOn ℝ ∞ (fun w : ℂ × ℂ => movingDivisorInnerPotential r hr w.1 w.2)
      (ball (0 : ℂ) (r / 4) ×ˢ ball (0 : ℂ) r) := by
  rintro ⟨q, z⟩ ⟨hq, hz⟩
  have hq' : ‖q‖ < r / 4 := by simpa only [mem_ball, dist_zero_right] using hq
  by_cases hzin : ‖z‖ ≤ r / 2
  · have he : ∀ᶠ y in 𝓝 z, movingDivisorCutoff r hr y = 1 :=
      (movingDivisorCutoff_eq_one_nhds r hr).filter_mono
        (nhds_le_nhdsSet (by simpa only [mem_closedBall, dist_zero_right] using hzin))
    have hpair : (fun w : ℂ × ℂ => movingDivisorInnerPotential r hr w.1 w.2)
        =ᶠ[𝓝 (q, z)] (fun _ => 0) := by
      filter_upwards [(continuous_snd.tendsto (q, z)).eventually he] with w hw
      simp only [movingDivisorInnerPotential, hw, sub_self, zero_mul]
    exact (contDiffAt_const.congr_of_eventuallyEq hpair).contDiffWithinAt
  · have hlog := divisorLogCocycle_analyticAt_joint C σ hSmooth p r hr hsub hq'
        (lt_of_not_ge hzin).le
    have hρ : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => movingDivisorCutoff r hr w.2 - 1)
        (q, z) :=
      ((movingDivisorCutoff_contDiff r hr).contDiffAt.comp (q, z)
        contDiffAt_snd).sub contDiffAt_const
    exact (hρ.mul ((hlog.contDiffAt (n := ∞)).restrict_scalars ℝ)).contDiffWithinAt

/-- The literal outer potential is jointly smooth on its fixed exterior
product open. No compact-support claim inside the annulus is made. -/
theorem movingDivisorOuterPotential_contDiffOn_joint :
    ContDiffOn ℝ ∞ (fun w : ℂ × ℂ => movingDivisorOuterPotential r hr w.1 w.2)
      (ball (0 : ℂ) (r / 4) ×ˢ {z : ℂ | r / 2 < ‖z‖}) := by
  rintro ⟨q, z⟩ ⟨hq, hz⟩
  have hq' : ‖q‖ < r / 4 := by simpa only [mem_ball, dist_zero_right] using hq
  have hlog := divisorLogCocycle_analyticAt_joint C σ hSmooth p r hr hsub hq' hz.le
  have hρ : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => movingDivisorCutoff r hr w.2) (q, z) :=
    (movingDivisorCutoff_contDiff r hr).contDiffAt.comp (q, z) contDiffAt_snd
  exact (hρ.mul ((hlog.contDiffAt (n := ∞)).restrict_scalars ℝ)).contDiffWithinAt

/-- The original inner potential is holomorphic in the parameter on the same
fixed disk; its plateau, not a logarithm at a pole, supplies the inner case. -/
theorem movingDivisorInnerPotential_analyticOnNhd_parameter {z : ℂ}
    (_hz : z ∈ ball (0 : ℂ) r) :
    AnalyticOnNhd ℂ (fun q => movingDivisorInnerPotential r hr q z)
      (ball (0 : ℂ) (r / 4)) := by
  intro q hq
  by_cases hzin : ‖z‖ ≤ r / 2
  · have he : (fun q => movingDivisorInnerPotential r hr q z) = fun _ : ℂ => 0 := by
      funext a
      simp only [movingDivisorInnerPotential,
        movingDivisorCutoff_eq_one_of_norm_le r hr hzin, sub_self, zero_mul]
    rw [he]
    exact analyticAt_const
  · have hq' : ‖q‖ < r / 4 := by simpa only [mem_ball, dist_zero_right] using hq
    have hlog := (divisorLogCocycle_analyticAt_joint C σ hSmooth p r hr hsub hq'
      (lt_of_not_ge hzin).le).curry_left
    exact analyticAt_const.mul hlog

/-- The original outer potential is holomorphic in the parameter on the same
fixed exterior; the cutoff is independent of the parameter. -/
theorem movingDivisorOuterPotential_analyticOnNhd_parameter {z : ℂ}
    (hz : r / 2 < ‖z‖) :
    AnalyticOnNhd ℂ (fun q => movingDivisorOuterPotential r hr q z)
      (ball (0 : ℂ) (r / 4)) := by
  intro q hq
  have hq' : ‖q‖ < r / 4 := by simpa only [mem_ball, dist_zero_right] using hq
  have hlog := (divisorLogCocycle_analyticAt_joint C σ hSmooth p r hr hsub hq' hz.le).curry_left
  exact analyticAt_const.mul hlog

end ArithCoh.Archimedean.ThetaFamily
