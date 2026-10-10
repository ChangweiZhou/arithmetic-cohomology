module

public import RequestProject.Archimedean.ChartWeightedDbarAdjointFormula

/-! The unit-cutoff frozen residual is expanded from its genuine time and
weighted spatial derivatives. This retains the source density A(y) H(y). -/

@[expose] public noncomputable section

open scoped ContDiff

namespace ArithCoh.Archimedean

theorem chartLocalDpartial_const_mul {f : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℝ f x) (c : ℂ) :
    chartLocalDpartial (fun z => c * f z) x = c * chartLocalDpartial f x := by
  unfold chartLocalDpartial
  rw [fderiv_const_mul hf c]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem localDbar_const_mul {f : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℝ f x) (c : ℂ) :
    localDbar (fun z => c * f z) x = c * localDbar f x := by
  unfold localDbar
  rw [fderiv_const_mul hf c]
  simp only [dbarCoefficient_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem chartCutoffFrozenHeatKernel_one (A H : ℂ → ℝ) (t : ℝ) (x y : ℂ) :
    chartCutoffFrozenHeatKernel A H (fun _ => 1) t x y =
      ((A y * H y : ℝ) : ℂ)⁻¹ * (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) := by
  unfold chartCutoffFrozenHeatKernel
  simp only [one_mul, div_eq_mul_inv]
  ring

theorem chartCutoffFrozenHeatResidual_one_formula (A H : ℂ → ℝ) {t : ℝ}
    (ht : 0 < t) (x y : ℂ) (hAx : 0 < A x) (hHx : 0 < H x) (hAy : 0 < A y)
    (hH : ContDiffAt ℝ ∞ H x) :
    chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y =
      ((A y * H y : ℝ) : ℂ)⁻¹ *
        (((A y : ℂ)⁻¹ - (A x : ℂ)⁻¹) *
            chartPlaneDpartial (fun z => chartPlaneDbar
              (fun w : ℂ => (chartFrozenHeatGaussian (A y) t (w - y) : ℂ)) z) x -
          (A x : ℂ)⁻¹ * chartHeatLogMetricDerivative H x *
            chartPlaneDbar (fun w : ℂ => (chartFrozenHeatGaussian (A y) t (w - y) : ℂ)) x) := by
  let c : ℂ := ((A y * H y : ℝ) : ℂ)⁻¹
  let G : ℂ → ℂ := fun z => (chartFrozenHeatGaussian (A y) t (z - y) : ℂ)
  let q : ℂ → ℂ := fun z => chartCutoffFrozenHeatKernel A H (fun _ => 1) t z y
  have hq : q = fun z => c * G z :=
    funext (fun z => chartCutoffFrozenHeatKernel_one A H t z y)
  have hG (z : ℂ) : DifferentiableAt ℝ G z :=
    (chartFrozenHeatGaussian_hasFDerivAt (A y) t z y).differentiableAt
  have hbar : (fun z => chartPlaneDbar G z) =
      (fun z => -((A y / t : ℝ) : ℂ) * (z - y) * G z) := by
    funext z
    exact chartFrozenHeatGaussian_dbar (A y) t z y
  have hGbar (z : ℂ) : DifferentiableAt ℝ (fun w => chartPlaneDbar G w) z := by
    rw [hbar]
    exact ((differentiableAt_const (-((A y / t : ℝ) : ℂ))).mul (differentiableAt_id.sub_const y)).mul (hG z)
  have hdb (z : ℂ) : localDbar q z = c * chartPlaneDbar G z := by
    rw [hq, localDbar_const_mul (hG z) c, localDbar_eq_chartPlaneDbar]
  have hdbfun : localDbar q = fun z => c * chartPlaneDbar G z := funext hdb
  have hdq : DifferentiableAt ℝ (localDbar q) x := by
    rw [hdbfun]
    exact (hGbar x).const_mul c
  have hdp : chartLocalDpartial (localDbar q) x =
      c * chartPlaneDpartial (fun z => chartPlaneDbar G z) x := by
    rw [hdbfun, chartLocalDpartial_const_mul (hGbar x) c, chartLocalDpartial_eq_plane]
  have htimefn : (fun τ : ℝ => chartCutoffFrozenHeatKernel A H (fun _ => 1) τ x y) =
      (fun τ => c * (chartFrozenHeatGaussian (A y) τ (x - y) : ℂ)) :=
    funext (fun τ => chartCutoffFrozenHeatKernel_one A H τ x y)
  have htime : deriv (fun τ : ℝ => chartCutoffFrozenHeatKernel A H (fun _ => 1) τ x y) t =
      c * ((A y : ℂ)⁻¹ * chartPlaneDpartial (fun z => chartPlaneDbar G z) x) := by
    rw [htimefn]
    simpa only [Complex.ofReal_inv] using
      ((chartFrozenHeatGaussian_heat (A y) hAy.ne' ht.ne' x y).const_mul c).deriv
  change deriv (fun τ : ℝ => chartCutoffFrozenHeatKernel A H (fun _ => 1) τ x y) t +
    chartWeightedLaplacianCoefficient A H q x = _
  rw [htime, chartWeightedLaplacianCoefficient_logMetric hH hAx hHx hdq, hdp, hdb]
  change c * ((A y : ℂ)⁻¹ * chartPlaneDpartial (fun z => chartPlaneDbar G z) x) +
      -(A x : ℂ)⁻¹ * (c * chartPlaneDpartial (fun z => chartPlaneDbar G z) x +
        chartHeatLogMetricDerivative H x * (c * chartPlaneDbar G x)) =
    c * (((A y : ℂ)⁻¹ - (A x : ℂ)⁻¹) *
      chartPlaneDpartial (fun z => chartPlaneDbar G z) x -
        (A x : ℂ)⁻¹ * chartHeatLogMetricDerivative H x * chartPlaneDbar G x)
  ring

end ArithCoh.Archimedean
