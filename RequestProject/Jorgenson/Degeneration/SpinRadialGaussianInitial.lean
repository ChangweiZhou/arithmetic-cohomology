module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Genuine Gaussian initial value on bounded continuous data -/
@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Topology Filter
open scoped NNReal BoundedContinuousFunction
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialGaussian_standard_map {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (gaussianReal 0 1).map (fun r => x + Real.sqrt (2 * t) * r) =
      gaussianReal x (radialGaussianVariance t) := by
  have hv : (⟨Real.sqrt (2 * t) ^ 2, sq_nonneg _⟩ : ℝ≥0) = radialGaussianVariance t := by
    apply NNReal.eq
    simp only [NNReal.coe_mk, radialGaussianVariance, Real.sq_sqrt (by positivity : 0 ≤ 2 * t),
      Real.coe_toNNReal (2 * t) (by positivity)]
  rw [show (fun r => x + Real.sqrt (2 * t) * r) =
    (fun r => x + r) ∘ (fun r => Real.sqrt (2 * t) * r) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul]
  simp only [mul_zero, mul_one, hv]
  simpa only [zero_add] using (gaussianReal_map_const_add (μ := 0) (v := radialGaussianVariance t) x)

theorem radialGaussian_integral_standard {t : ℝ} (ht : 0 < t) (x : ℝ) (f : ℝ →ᵇ ℂ) :
    (∫ y, (radialGaussianKernel t x y : ℂ) * f y) =
      ∫ r, f (x + Real.sqrt (2 * t) * r) ∂gaussianReal 0 1 := by
  have he : (∫ y, (radialGaussianKernel t x y : ℂ) * f y) =
      ∫ y, f y ∂gaussianReal x (radialGaussianVariance t) := by
    symm
    simpa only [radialGaussianKernel, Complex.real_smul] using
      (integral_gaussianReal_eq_integral_smul (f := fun y => f y) (radialGaussianVariance_ne_zero ht))
  rw [he, ← radialGaussian_standard_map ht x]
  exact integral_map (by fun_prop) f.continuous.aestronglyMeasurable

/-- Actual initial value of the literal Gaussian integral, with no initial-value input. -/
theorem radialGaussian_initial_boundedContinuous (x : ℝ) (f : ℝ →ᵇ ℂ) :
    Tendsto (fun t => ∫ y, (radialGaussianKernel t x y : ℂ) * f y)
      (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hs : Tendsto (fun t : ℝ => Real.sqrt (2 * t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (2 * (0 : ℝ))).comp (tendsto_const_nhds.mul hid)
  have hlim (r : ℝ) : Tendsto (fun t : ℝ => f (x + Real.sqrt (2 * t) * r))
      (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    apply f.continuous.continuousAt.tendsto.comp
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hs.mul_const r)
  have hh := tendsto_integral_filter_of_dominated_convergence
    (μ := gaussianReal 0 1) (fun _ : ℝ => ‖f‖)
    (F := fun t r : ℝ => f (x + Real.sqrt (2 * t) * r)) (f := fun _ => f x)
    (Eventually.of_forall fun t => (f.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun r => f.norm_coe_le_norm _)
    (integrable_const ‖f‖) (Eventually.of_forall hlim)
  have hi : Tendsto (fun t => ∫ r, f (x + Real.sqrt (2 * t) * r) ∂gaussianReal 0 1)
      (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by simpa using hh
  apply hi.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact (radialGaussian_integral_standard ht x f).symm

end ArithCoh.Jorgenson.Degeneration.Spin
