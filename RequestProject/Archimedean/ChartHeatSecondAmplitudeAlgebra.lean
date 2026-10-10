module

public import RequestProject.Archimedean.ChartHeatNormalizedAmplitudeBounds

/-! Product estimates for the actual two-endpoint residual amplitude.
The relative displacement is retained throughout the estimate. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

theorem chartHeatSecondAmplitude_bound {b f M k l : ℝ} {D ξ : ℂ}
    (hM : 1 ≤ M) (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hb : |b| ≤ M) (hD : ‖D‖ ≤ M) (hf : |f| ≤ M * ‖ξ‖) :
    ‖(f : ℂ) * ((-k + b * l : ℝ) : ℂ) + (b * k : ℝ) * D * ξ‖ ≤
      2 * M ^ 2 * ‖ξ‖ * (k + l) := by
  have hM0 : 0 ≤ M := by linarith
  have hP : |-k + b * l| ≤ M * (k + l) := by
    calc
      _ ≤ |-k| + |b * l| := abs_add_le _ _
      _ = k + |b| * l := by rw [abs_neg, abs_of_nonneg hk, abs_mul, abs_of_nonneg hl]
      _ ≤ k + M * l := by gcongr
      _ ≤ M * (k + l) := by nlinarith
  calc
    _ ≤ |f| * |-k + b * l| + |b| * k * ‖D‖ * ‖ξ‖ := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hk] using norm_add_le
          ((f : ℂ) * ((-k + b * l : ℝ) : ℂ)) ((b * k : ℝ) * D * ξ)
    _ ≤ (M * ‖ξ‖) * (M * (k + l)) + M * k * M * ‖ξ‖ := by gcongr
    _ ≤ (M * ‖ξ‖) * (M * (k + l)) + M * (k + l) * M * ‖ξ‖ := by
      gcongr
      exact le_add_of_nonneg_right hl
    _ = _ := by ring

/-- The polynomial and drift terms are estimated together before Gaussian
absorption. Keeping `‖ξ‖` is essential at the inner time endpoint. -/
theorem chartHeatSecondAmplitude_difference_bound
    {a b f f₀ M L e S k l : ℝ} {D D₀ ξ : ℂ}
    (hM : 1 ≤ M) (hL : 0 ≤ L) (he : 0 ≤ e) (hS : 0 ≤ S)
    (hk : 0 ≤ k) (hl : 0 ≤ l)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hD : ‖D‖ ≤ M)
    (hf₀ : |f₀| ≤ M * ‖ξ‖)
    (hf : |f - f₀| ≤ L * e * S * ‖ξ‖)
    (hba : |b - a| ≤ M * e * S)
    (hDD : ‖D - D₀‖ ≤ M * e * S) :
    ‖(f : ℂ) * ((-k + b * l : ℝ) : ℂ) + (b * k : ℝ) * D * ξ -
      ((f₀ : ℂ) * ((-k + a * l : ℝ) : ℂ) + (a * k : ℝ) * D₀ * ξ)‖ ≤
      (L * M + 2 * M ^ 2) * e * S * ‖ξ‖ * (k + l) := by
  have hM0 : 0 ≤ M := by linarith
  have hP : |-k + b * l| ≤ M * (k + l) := by
    calc
      _ ≤ |-k| + |b * l| := abs_add_le _ _
      _ = k + |b| * l := by rw [abs_neg, abs_of_nonneg hk, abs_mul, abs_of_nonneg hl]
      _ ≤ k + M * l := by gcongr
      _ ≤ M * (k + l) := by nlinarith
  have hid : (f : ℂ) * ((-k + b * l : ℝ) : ℂ) + (b * k : ℝ) * D * ξ -
      ((f₀ : ℂ) * ((-k + a * l : ℝ) : ℂ) + (a * k : ℝ) * D₀ * ξ) =
      ((f - f₀ : ℝ) : ℂ) * ((-k + b * l : ℝ) : ℂ) +
        (f₀ : ℂ) * ((b - a : ℝ) : ℂ) * (l : ℂ) +
        (((b - a : ℝ) : ℂ) * D + (a : ℂ) * (D - D₀)) * (k : ℂ) * ξ := by
    push_cast
    ring
  have hDrift : ‖((b - a : ℝ) : ℂ) * D + (a : ℂ) * (D - D₀)‖ ≤
      2 * M ^ 2 * e * S := by
    calc
      _ ≤ |b - a| * ‖D‖ + |a| * ‖D - D₀‖ := by
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using norm_add_le
          (((b - a : ℝ) : ℂ) * D) ((a : ℂ) * (D - D₀))
      _ ≤ (M * e * S) * M + M * (M * e * S) := by gcongr
      _ = _ := by ring
  rw [hid]
  calc
    _ ≤ ‖((f - f₀ : ℝ) : ℂ) * ((-k + b * l : ℝ) : ℂ)‖ +
        ‖(f₀ : ℂ) * ((b - a : ℝ) : ℂ) * (l : ℂ)‖ +
        ‖(((b - a : ℝ) : ℂ) * D + (a : ℂ) * (D - D₀)) * (k : ℂ) * ξ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = |f - f₀| * |-k + b * l| + |f₀| * |b - a| * l +
        ‖((b - a : ℝ) : ℂ) * D + (a : ℂ) * (D - D₀)‖ * k * ‖ξ‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hk, abs_of_nonneg hl]
    _ ≤ (L * e * S * ‖ξ‖) * (M * (k + l)) +
        (M * ‖ξ‖) * (M * e * S) * l +
        (2 * M ^ 2 * e * S) * k * ‖ξ‖ := by gcongr
    _ ≤ (L * e * S * ‖ξ‖) * (M * (k + l)) +
        (2 * M * ‖ξ‖) * (M * e * S) * l +
        (2 * M ^ 2 * e * S) * k * ‖ξ‖ := by
      gcongr
      nlinarith [norm_nonneg ξ]
    _ = _ := by ring

end ArithCoh.Archimedean
