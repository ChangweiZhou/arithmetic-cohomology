module

public import RequestProject.Archimedean.ChartFrozenResidualExpansion

/-! The genuine weighted cutoff residual differs from the unit-cutoff
residual by the actual three product-rule terms. No receiving cutoff factor
is inserted into the already squared target cutoff. -/

@[expose] public noncomputable section

open TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem chartLocalDpartial_add {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    chartLocalDpartial (fun z => f z + g z) x =
      chartLocalDpartial f x + chartLocalDpartial g x := by
  unfold chartLocalDpartial
  rw [fderiv_fun_add hf hg]
  simp only [ContinuousLinearMap.add_apply]
  ring

theorem chartWeightedLaplacianCoefficient_mul {A H : ℂ → ℝ} {f g : ℂ → ℂ} {x : ℂ}
    (hH : ContDiffAt ℝ ∞ H x) (hAx : 0 < A x) (hHx : 0 < H x)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hdf : Differentiable ℝ (localDbar f)) (hdg : Differentiable ℝ (localDbar g)) :
    chartWeightedLaplacianCoefficient A H (fun z => f z * g z) x =
      f x * chartWeightedLaplacianCoefficient A H g x +
        g x * chartWeightedLaplacianCoefficient A H f x -
        (A x : ℂ)⁻¹ * (chartLocalDpartial f x * localDbar g x +
          chartLocalDpartial g x * localDbar f x) := by
  have he : localDbar (fun z => f z * g z) =
      fun z => f z * localDbar g z + g z * localDbar f z :=
    funext (fun z => chartLocalDbar_mul (hf z) (hg z))
  have hd : DifferentiableAt ℝ (localDbar (fun z => f z * g z)) x := by
    rw [he]
    exact ((hf x).mul (hdg x)).add ((hg x).mul (hdf x))
  rw [chartWeightedLaplacianCoefficient_logMetric hH hAx hHx hd,
    chartWeightedLaplacianCoefficient_logMetric hH hAx hHx (hdg x),
    chartWeightedLaplacianCoefficient_logMetric hH hAx hHx (hdf x), he]
  rw [chartLocalDpartial_add (f := fun z => f z * localDbar g z)
      (g := fun z => g z * localDbar f z) ((hf x).mul (hdg x)) ((hg x).mul (hdf x)),
    chartLocalDpartial_mul (hf x) (hdg x), chartLocalDpartial_mul (hg x) (hdf x)]
  ring

theorem differentiable_chartCutoffFrozenHeatKernel_one (A H : ℂ → ℝ) (t : ℝ) (y : ℂ) :
    Differentiable ℝ (fun x => chartCutoffFrozenHeatKernel A H (fun _ => 1) t x y) := by
  have he : (fun x => chartCutoffFrozenHeatKernel A H (fun _ => 1) t x y) =
      (fun x => ((A y * H y : ℝ) : ℂ)⁻¹ *
        (chartFrozenHeatGaussian (A y) t (x - y) : ℂ)) :=
    funext (fun x => chartCutoffFrozenHeatKernel_one A H t x y)
  rw [he]
  intro x
  exact (chartFrozenHeatGaussian_hasFDerivAt (A y) t x y).differentiableAt.const_mul _

theorem differentiable_dbar_chartCutoffFrozenHeatKernel_one (A H : ℂ → ℝ) (t : ℝ) (y : ℂ) :
    Differentiable ℝ (localDbar (fun x => chartCutoffFrozenHeatKernel A H (fun _ => 1) t x y)) := by
  let c : ℂ := ((A y * H y : ℝ) : ℂ)⁻¹
  let G : ℂ → ℂ := fun x => (chartFrozenHeatGaussian (A y) t (x - y) : ℂ)
  have hG (x : ℂ) : DifferentiableAt ℝ G x :=
    (chartFrozenHeatGaussian_hasFDerivAt (A y) t x y).differentiableAt
  have hq : (fun x => chartCutoffFrozenHeatKernel A H (fun _ => 1) t x y) =
      (fun x => c * G x) := funext (fun x => chartCutoffFrozenHeatKernel_one A H t x y)
  have hd : localDbar (fun x => chartCutoffFrozenHeatKernel A H (fun _ => 1) t x y) =
      fun x => c * (-((A y / t : ℝ) : ℂ) * (x - y) * G x) := by
    rw [hq]
    funext x
    rw [localDbar_const_mul (hG x) c]
    exact congrArg (fun w : ℂ => c * w)
      ((localDbar_eq_chartPlaneDbar G x).trans (chartFrozenHeatGaussian_dbar (A y) t x y))
  rw [hd]
  intro x
  exact (((differentiableAt_const (-((A y / t : ℝ) : ℂ))).mul (differentiableAt_id.sub_const y)).mul (hG x)).const_mul c

theorem chartCutoffFrozenHeatKernel_eq_cutoff_mul (A H : ℂ → ℝ) (θ : ℂ → ℂ)
    (t : ℝ) (x y : ℂ) :
    chartCutoffFrozenHeatKernel A H θ t x y =
      θ x * chartCutoffFrozenHeatKernel A H (fun _ => 1) t x y := by
  unfold chartCutoffFrozenHeatKernel
  ring

theorem chartCutoffFrozenHeatResidual_product_formula {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (θ : 𝓓(Ω, ℂ)) (t : ℝ) (x y : ℂ)
    (hAx : 0 < A x) (hHx : 0 < H x) (hH : ContDiffAt ℝ ∞ H x) :
    chartCutoffFrozenHeatResidual A H θ t x y =
      θ x * chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y +
        chartCutoffFrozenHeatKernel A H (fun _ => 1) t x y *
          chartWeightedLaplacianCoefficient A H θ x -
        (A x : ℂ)⁻¹ *
          (chartLocalDpartial θ x *
              localDbar (fun z => chartCutoffFrozenHeatKernel A H (fun _ => 1) t z y) x +
            chartLocalDpartial (fun z => chartCutoffFrozenHeatKernel A H (fun _ => 1) t z y) x *
              localDbar θ x) := by
  let q : ℂ → ℂ := fun z => chartCutoffFrozenHeatKernel A H (fun _ => 1) t z y
  have htime : (fun τ : ℝ => chartCutoffFrozenHeatKernel A H θ τ x y) =
      (fun τ => θ x * chartCutoffFrozenHeatKernel A H (fun _ => 1) τ x y) :=
    funext (fun τ => chartCutoffFrozenHeatKernel_eq_cutoff_mul A H θ τ x y)
  have hspace : (fun z => chartCutoffFrozenHeatKernel A H θ t z y) =
      (fun z => θ z * q z) :=
    funext (fun z => chartCutoffFrozenHeatKernel_eq_cutoff_mul A H θ t z y)
  have hθ : Differentiable ℝ (θ : ℂ → ℂ) := θ.contDiff.differentiable (by simp)
  have hdθ : Differentiable ℝ (localDbar θ) :=
    (chartDbar Ω θ).contDiff.differentiable (by simp)
  have hq : Differentiable ℝ q := differentiable_chartCutoffFrozenHeatKernel_one A H t y
  have hdq : Differentiable ℝ (localDbar q) :=
    differentiable_dbar_chartCutoffFrozenHeatKernel_one A H t y
  unfold chartCutoffFrozenHeatResidual
  rw [htime, hspace, deriv_const_mul_field,
    chartWeightedLaplacianCoefficient_mul hH hAx hHx hθ hq hdθ hdq]
  ring

end ArithCoh.Archimedean
