module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianSchur
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianInitial

/-! # Gaussian evolution and the original compact smooth test pairing -/
@[expose] public noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace BoundedContinuousFunction
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialGaussianEvolution (t : ℝ) : RadialL2 →L[ℂ] RadialL2 :=
  if ht : 0 < t then radialGaussianOperator t ht else 1

theorem radialGaussianEvolution_positive {t : ℝ} (ht : 0 < t) :
    radialGaussianEvolution t = radialGaussianOperator t ht := by
  simp only [radialGaussianEvolution, dif_pos ht]

theorem radialGaussianEvolution_norm_le (t : ℝ) : ‖radialGaussianEvolution t‖ ≤ 1 := by
  by_cases ht : 0 < t
  · rw [radialGaussianEvolution_positive ht]
    exact radialGaussianOperator_norm_le t ht
  · simpa only [radialGaussianEvolution, dif_neg ht] using
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := RadialL2))

theorem radialGaussianEvolution_contracts (t : ℝ) (u : RadialL2) :
    ‖radialGaussianEvolution t u‖ ≤ ‖u‖ :=
  ((radialGaussianEvolution t).le_opNorm u).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (radialGaussianEvolution_norm_le t) (norm_nonneg u))

theorem radialGaussian_integral_norm_le {t : ℝ} (ht : 0 < t) (x : ℝ) (f : ℝ →ᵇ ℂ) :
    ‖∫ y, (radialGaussianKernel t x y : ℂ) * f y‖ ≤ ‖f‖ := by
  calc
    _ ≤ ∫ y, radialGaussianKernel t x y * ‖f‖ :=
      norm_integral_le_of_norm_le ((radialGaussianKernel_row_integrable t x).mul_const ‖f‖)
        (Eventually.of_forall fun y => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (radialGaussianKernel_nonneg t x y)]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm y) (radialGaussianKernel_nonneg t x y))
    _ = _ := by rw [integral_mul_const, radialGaussianKernel_row_mass ht, one_mul]

theorem radialGaussianEvolution_test_pair {t : ℝ} (ht : 0 < t) (f : RadialTest) :
    ⟪testL2 f, radialGaussianEvolution t (testL2 f)⟫_ℂ =
      ∫ x, star (f x) * (∫ y, (radialGaussianKernel t x y : ℂ) * f y) := by
  rw [radialGaussianEvolution_positive ht, L2.inner_def]
  have he (x : ℝ) : (∫ y, (radialGaussianKernel t x y : ℂ) * testL2 f y) =
      ∫ y, (radialGaussianKernel t x y : ℂ) * f y :=
    integral_congr_ae ((coeFn_testL2 f).mono fun y hy =>
      congrArg (fun z : ℂ => (radialGaussianKernel t x y : ℂ) * z) hy)
  apply integral_congr_ae
  filter_upwards [coeFn_testL2 f, radialGaussianOperator_ae t ht (testL2 f)] with x h1 h2
  rw [h1, h2, he x]
  simp only [RCLike.inner_apply, Complex.star_def]
  ring

theorem radialGaussianEvolution_test_pair_initial (f : RadialTest) :
    Tendsto (fun t => ⟪testL2 f, radialGaussianEvolution t (testL2 f)⟫_ℂ)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪testL2 f, testL2 f⟫_ℂ) := by
  let F : ℝ →ᵇ ℂ := f
  have hmeas (t : ℝ) : Measurable (fun p : ℝ × ℝ =>
      (radialGaussianKernel t p.1 p.2 : ℂ) * f p.2) :=
    (Complex.continuous_ofReal.comp (radialGaussianKernel_joint_continuous t)).measurable.mul
      (f.contDiff.continuous.measurable.comp measurable_snd)
  have hh := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (fun x => ‖f x‖ * ‖F‖)
    (F := fun t x : ℝ => star (f x) * (∫ y, (radialGaussianKernel t x y : ℂ) * f y))
    (f := fun x => star (f x) * f x)
    (Eventually.of_forall fun t => f.contDiff.continuous.star.aestronglyMeasurable.mul
      (hmeas t).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
    (by
      filter_upwards [eventually_mem_nhdsWithin] with t ht
      apply Eventually.of_forall
      intro x
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (radialGaussian_integral_norm_le ht x F) (norm_nonneg _))
    ((f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm.mul_const ‖F‖)
    (Eventually.of_forall fun x => tendsto_const_nhds.mul (radialGaussian_initial_boundedContinuous x F))
  rw [← testL2_inner f f] at hh
  apply hh.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact (radialGaussianEvolution_test_pair ht f).symm

end ArithCoh.Jorgenson.Degeneration.Spin
