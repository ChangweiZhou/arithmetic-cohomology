module

public import RequestProject.Archimedean.ChartFrozenResidualPolynomial
public import RequestProject.Archimedean.ChartFrozenGaussianPolynomialBound

/-! Polynomial estimates for the actual differential residual. All
coefficient bounds in these local estimates are supplied by compactness
in the compact-chart consumer, before Gaussian absorption is applied. -/

@[expose] public noncomputable section

open TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem chartCutoffFrozenHeatResidual_one_density_norm_le (A H : ℂ → ℝ)
    {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (x y : ℂ)
    (hAx : 0 < A x) (hHx : 0 < H x) (hAy : 0 < A y) (hHy : 0 < H y)
    (hH : ContDiffAt ℝ ∞ H x)
    (hInv : ‖(A x : ℂ)⁻¹‖ ≤ M) (hAyM : A y ≤ M)
    (hLip : ‖A x - A y‖ ≤ M * ‖x - y‖)
    (hD : ‖chartHeatLogMetricDerivative H x‖ ≤ M) :
    ‖((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y‖ ≤
      (M ^ 3 * ‖x - y‖ ^ 3 / t ^ 2 + (M ^ 2 + M ^ 3) * ‖x - y‖ / t) *
        chartFrozenHeatGaussian (A y) t (x - y) := by
  have hg := chartFrozenHeatGaussian_nonneg hAy ht (x - y)
  have htime : ‖-(t : ℂ)⁻¹ + (A y : ℂ) * (‖x - y‖ ^ 2 : ℝ) / (t : ℂ) ^ 2‖ ≤
      1 / t + M * ‖x - y‖ ^ 2 / t ^ 2 := by
    calc
      _ ≤ ‖-(t : ℂ)⁻¹‖ + ‖(A y : ℂ) * (‖x - y‖ ^ 2 : ℝ) / (t : ℂ) ^ 2‖ := norm_add_le _ _
      _ = 1 / t + A y * ‖x - y‖ ^ 2 / t ^ 2 := by
        simp only [norm_neg, norm_inv, norm_mul, norm_div, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hAy,
          abs_of_nonneg (norm_nonneg (x - y)), one_div]
      _ ≤ _ := by gcongr
  have hbracket :
      ‖((A x : ℂ) - (A y : ℂ)) *
          (-(t : ℂ)⁻¹ + (A y : ℂ) * (‖x - y‖ ^ 2 : ℝ) / (t : ℂ) ^ 2) +
        ((A y / t : ℝ) : ℂ) * chartHeatLogMetricDerivative H x * (x - y)‖ ≤
      (M * ‖x - y‖) * (1 / t + M * ‖x - y‖ ^ 2 / t ^ 2) +
        (M / t) * M * ‖x - y‖ := by
    calc
      _ ≤ ‖((A x : ℂ) - (A y : ℂ)) *
          (-(t : ℂ)⁻¹ + (A y : ℂ) * (‖x - y‖ ^ 2 : ℝ) / (t : ℂ) ^ 2)‖ +
        ‖((A y / t : ℝ) : ℂ) * chartHeatLogMetricDerivative H x * (x - y)‖ := norm_add_le _ _
      _ = ‖A x - A y‖ *
          ‖-(t : ℂ)⁻¹ + (A y : ℂ) * (‖x - y‖ ^ 2 : ℝ) / (t : ℂ) ^ 2‖ +
        (A y / t) * ‖chartHeatLogMetricDerivative H x‖ * ‖x - y‖ := by
          simp only [norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (div_pos hAy ht)]
      _ ≤ _ := by gcongr
  rw [chartCutoffFrozenHeatResidual_one_density_polynomial A H ht x y hAx hHx hAy hHy hH,
    div_eq_mul_inv, norm_mul, norm_mul]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg]
  calc
    _ ≤ (chartFrozenHeatGaussian (A y) t (x - y) * M) *
        ((M * ‖x - y‖) * (1 / t + M * ‖x - y‖ ^ 2 / t ^ 2) +
          (M / t) * M * ‖x - y‖) := by
      gcongr
    _ = _ := by ring

theorem chartCutoffFrozenHeatResidual_density_norm_le (A H : ℂ → ℝ)
    {Ω : Opens ℂ} (θ : 𝓓(Ω, ℂ)) {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (x y : ℂ)
    (hAx : 0 < A x) (hHx : 0 < H x) (hAy : 0 < A y) (hHy : 0 < H y)
    (hH : ContDiffAt ℝ ∞ H x)
    (hInv : ‖(A x : ℂ)⁻¹‖ ≤ M) (hAyM : A y ≤ M)
    (hLip : ‖A x - A y‖ ≤ M * ‖x - y‖)
    (hD : ‖chartHeatLogMetricDerivative H x‖ ≤ M)
    (hθ : ‖θ x‖ ≤ M) (hLθ : ‖chartWeightedLaplacianCoefficient A H θ x‖ ≤ M)
    (hpθ : ‖chartLocalDpartial θ x‖ ≤ M) (hbθ : ‖localDbar θ x‖ ≤ M) :
    ‖((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H θ t x y‖ ≤
      (M + (3 * M ^ 3 + M ^ 4) * ‖x - y‖ / t + M ^ 4 * ‖x - y‖ ^ 3 / t ^ 2) *
        chartFrozenHeatGaussian (A y) t (x - y) := by
  let G := chartFrozenHeatGaussian (A y) t (x - y)
  have hg : 0 ≤ G := chartFrozenHeatGaussian_nonneg hAy ht (x - y)
  have hu := chartCutoffFrozenHeatResidual_one_density_norm_le A H ht hM x y
    hAx hHx hAy hHy hH hInv hAyM hLip hD
  have hcross : ‖chartLocalDpartial θ x * (x - y) + star (x - y) * localDbar θ x‖ ≤
      M * ‖x - y‖ + ‖x - y‖ * M := by
    calc
      _ ≤ ‖chartLocalDpartial θ x * (x - y)‖ + ‖star (x - y) * localDbar θ x‖ := norm_add_le _ _
      _ = ‖chartLocalDpartial θ x‖ * ‖x - y‖ + ‖x - y‖ * ‖localDbar θ x‖ := by
        simp only [norm_mul, norm_star]
      _ ≤ _ := by gcongr
  rw [chartCutoffFrozenHeatResidual_density_product A H θ ht x y hAx hHx hAy hHy hH]
  calc
    _ ≤ ‖θ x * (((A y * H y : ℝ) : ℂ) *
          chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y)‖ +
        ‖(G : ℂ) * chartWeightedLaplacianCoefficient A H θ x‖ +
        ‖(A x : ℂ)⁻¹ * ((A y / t : ℝ) : ℂ) * (G : ℂ) *
          (chartLocalDpartial θ x * (x - y) + star (x - y) * localDbar θ x)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖θ x‖ * ‖((A y * H y : ℝ) : ℂ) *
          chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y‖ +
        G * ‖chartWeightedLaplacianCoefficient A H θ x‖ +
        ‖(A x : ℂ)⁻¹‖ * (A y / t) * G *
          ‖chartLocalDpartial θ x * (x - y) + star (x - y) * localDbar θ x‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hAy ht), abs_of_nonneg hg]
    _ ≤ M * ((M ^ 3 * ‖x - y‖ ^ 3 / t ^ 2 + (M ^ 2 + M ^ 3) * ‖x - y‖ / t) * G) +
        G * M + M * (M / t) * G * (M * ‖x - y‖ + ‖x - y‖ * M) := by
      gcongr
    _ = _ := by dsimp [G]; ring

end ArithCoh.Archimedean
