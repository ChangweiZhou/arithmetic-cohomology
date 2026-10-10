module

public import RequestProject.Archimedean.ChartHeatSecondDiagonalDensity
public import RequestProject.Archimedean.ChartHeatSecondDensityRemainder

/-! Exact epsilon scaling of the literal original two-residual density.
The epsilon^8 multiplier is the product of two real-time and two planar
Jacobian factors. No Taylor approximation is used in this identity. -/

@[expose] public noncomputable section

open scoped ContDiff

namespace ArithCoh.Archimedean

theorem chartHeatSecondAmplitude_rescale (A H : ℂ → ℝ) (x p q : ℂ)
    {ε v : ℝ} (hε : ε ≠ 0) (hv : v ≠ 0) :
    (ε : ℂ) * chartHeatFirstDiagonalAmplitude A H (ε ^ 2 * v)
        (x + ε • q) (x + ε • p) =
      chartHeatSecondRescaledAmplitude A H x ε v p q := by
  have hd : x + ε • p - (x + ε • q) = ε • (p-q) := by
    rw [smul_sub]
    abel
  have hn : ‖x + ε • p - (x + ε • q)‖ ^ 2 = ε ^ 2 * ‖p-q‖ ^ 2 := by
    rw [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  unfold chartHeatFirstDiagonalAmplitude chartHeatSecondRescaledAmplitude
  rw [hn, hd]
  simp only [Complex.real_smul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hε, Complex.ofReal_ne_zero.mpr hv]
  <;> ring

theorem chartHeatSecondDiagonalDensity_rescaled_jacobian
    {A H : ℂ → ℝ} {ε u v w : ℝ} (hε : 0 < ε)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (x p q : ℂ)
    (hAx : 0 < A x) (hHx : 0 < H x)
    (hAp : 0 < A (x + ε • p)) (hHp : 0 < H (x + ε • p))
    (hAq : 0 < A (x + ε • q)) (hHq : 0 < H (x + ε • q))
    (hHpd : ContDiffAt ℝ ∞ H (x + ε • p))
    (hHqd : ContDiffAt ℝ ∞ H (x + ε • q)) :
    ε ^ 8 • chartHeatSecondDiagonalDensity A H (ε ^ 2 * u) (ε ^ 2 * v) (ε ^ 2 * w)
        x (x + ε • p) (x + ε • q) =
      chartHeatSecondRescaledMetricDensity A H x ε u v w p q := by
  let z := x + ε • p
  let y := x + ε • q
  have ht : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hp : ‖z-x‖ ^ 2 = ε ^ 2 * ‖p‖ ^ 2 := by
    dsimp only [z]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hq : ‖y-x‖ ^ 2 = ε ^ 2 * ‖q‖ ^ 2 := by
    dsimp only [y]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hd : z-y = ε • (p-q) := by dsimp only [z,y]; rw [smul_sub]; abel
  have hpq : ‖z-y‖ ^ 2 = ε ^ 2 * ‖p-q‖ ^ 2 := by
    rw [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hearg : -(A z / (ε ^ 2 * u)) * ‖z-x‖ ^ 2 +
      -(A y / (ε ^ 2 * v)) * ‖z-y‖ ^ 2 + -(A x / (ε ^ 2 * w)) * ‖y-x‖ ^ 2 =
      -(A z * (‖p‖ ^ 2 / u) + A y * (‖p-q‖ ^ 2 / v) + A x * (‖q‖ ^ 2 / w)) := by
    rw [hp,hq,hpq]
    field_simp [hε.ne',hu.ne',hv.ne',hw.ne']
    <;> ring
  have he : (Real.exp (-(A z / (ε ^ 2 * u)) * ‖z-x‖ ^ 2) : ℂ) *
      (Real.exp (-(A y / (ε ^ 2 * v)) * ‖z-y‖ ^ 2) : ℂ) *
      (Real.exp (-(A x / (ε ^ 2 * w)) * ‖y-x‖ ^ 2) : ℂ) =
      (chartHeatSecondMetricExponential A x ε u v w p q : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add, hearg]
    rfl
  have hcoeff : ((ε ^ 8 : ℝ) : ℂ) *
      ((Real.pi ^ 3 * H x * (ε ^ 2 * u) * (ε ^ 2 * v) * (ε ^ 2 * w) : ℝ) : ℂ)⁻¹ =
      (((Real.pi ^ 3 * H x * u * v * w)⁻¹ : ℝ) : ℂ) * (ε : ℂ) ^ 2 := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      Complex.ofReal_ne_zero.mpr hHx.ne', Complex.ofReal_ne_zero.mpr hε.ne',
      Complex.ofReal_ne_zero.mpr hu.ne', Complex.ofReal_ne_zero.mpr hv.ne',
      Complex.ofReal_ne_zero.mpr hw.ne']
    <;> ring
  have hBv : (ε : ℂ) * chartHeatFirstDiagonalAmplitude A H (ε ^ 2 * v) y z =
      chartHeatSecondRescaledAmplitude A H x ε v p q :=
    chartHeatSecondAmplitude_rescale A H x p q hε.ne' hv.ne'
  have hBw : (ε : ℂ) * chartHeatFirstDiagonalAmplitude A H (ε ^ 2 * w) x y =
      chartHeatSecondRescaledAmplitude A H x ε w q 0 := by
    simpa only [smul_zero,add_zero] using
      chartHeatSecondAmplitude_rescale A H x q 0 hε.ne' hw.ne'
  change ε ^ 8 • chartHeatSecondDiagonalDensity A H (ε ^ 2 * u) (ε ^ 2 * v) (ε ^ 2 * w) x z y = _
  rw [chartHeatSecondDiagonalDensity_formula (mul_pos ht hu) (mul_pos ht hv) (mul_pos ht hw)
    x z y hAx hHx hAp hHp hAq hHq hHpd hHqd, Complex.real_smul]
  calc
    _ = (((ε ^ 8 : ℝ) : ℂ) *
        ((Real.pi ^ 3 * H x * (ε ^ 2 * u) * (ε ^ 2 * v) * (ε ^ 2 * w) : ℝ) : ℂ)⁻¹) *
        (chartHeatFirstDiagonalAmplitude A H (ε ^ 2 * v) y z *
          chartHeatFirstDiagonalAmplitude A H (ε ^ 2 * w) x y) *
        ((Real.exp (-(A z / (ε ^ 2 * u)) * ‖z-x‖ ^ 2) : ℂ) *
          (Real.exp (-(A y / (ε ^ 2 * v)) * ‖z-y‖ ^ 2) : ℂ) *
          (Real.exp (-(A x / (ε ^ 2 * w)) * ‖y-x‖ ^ 2) : ℂ)) := by ring
    _ = (((Real.pi ^ 3 * H x * u * v * w)⁻¹ : ℝ) : ℂ) *
        (((ε : ℂ) * chartHeatFirstDiagonalAmplitude A H (ε ^ 2 * v) y z) *
          ((ε : ℂ) * chartHeatFirstDiagonalAmplitude A H (ε ^ 2 * w) x y)) *
        (chartHeatSecondMetricExponential A x ε u v w p q : ℂ) := by rw [hcoeff,he]; ring
    _ = _ := by
      rw [hBv,hBw]
      unfold chartHeatSecondRescaledMetricDensity chartHeatSecondRescaledNumerator
      ring

end ArithCoh.Archimedean
