module

public import RequestProject.Archimedean.ChartHeatFirstDiagonalDensity
public import RequestProject.Archimedean.ChartHeatNormalizedDiagonalJets

/-! Exact endpoint normalization of the original weighted diagonal density.
The two Jacobians are retained until the metric-dependent density is expanded. -/

@[expose] public noncomputable section

open scoped ContDiff

namespace ArithCoh.Archimedean

theorem chartHeatFirstDiagonalDensity_normalized_jacobian {A H : ℂ → ℝ}
    {ε v : ℝ} {x r : ℂ} (hε : 0 < ε) (hv : 0 < v) (hv1 : v < 1)
    (hH : ContDiffAt ℝ ∞ H (x + (ε * Real.sqrt (v * (1 - v))) • r))
    (hAx : 0 < A x) (hHx : 0 < H x)
    (hAz : 0 < A (x + (ε * Real.sqrt (v * (1 - v))) • r))
    (hHz : 0 < H (x + (ε * Real.sqrt (v * (1 - v))) • r)) :
    (ε ^ 2 * (ε * Real.sqrt (v * (1 - v))) ^ 2) •
      chartHeatFirstDiagonalDensity A H (ε ^ 2 * (1 - v)) (ε ^ 2 * v) x
        (x + (ε * Real.sqrt (v * (1 - v))) • r) =
      (((Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ : ℝ) : ℂ) *
        chartHeatNormalizedDiagonalNumerator A H x v r (ε * Real.sqrt (v * (1 - v))) := by
  let q := Real.sqrt (v * (1 - v))
  let δ := ε * q
  let z := x + δ • r
  have hq2 : q ^ 2 = v * (1 - v) :=
    Real.sq_sqrt (mul_nonneg hv.le (sub_nonneg.mpr hv1.le))
  have hδ2 : δ ^ 2 = ε ^ 2 * v * (1 - v) := by
    dsimp only [δ]
    rw [mul_pow, hq2]
    ring
  have hdz : z - x = δ • r := by
    dsimp only [z]
    abel
  have hdist : ‖z - x‖ ^ 2 = δ ^ 2 * ‖r‖ ^ 2 := by
    rw [hdz, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hu : 0 < ε ^ 2 * (1 - v) := mul_pos (sq_pos_of_pos hε) (sub_pos.mpr hv1)
  have hs : 0 < ε ^ 2 * v := mul_pos (sq_pos_of_pos hε) hv
  have hexponent :
      -(A z / (ε ^ 2 * (1 - v))) * ‖z - x‖ ^ 2 +
        -(A x / (ε ^ 2 * v)) * ‖z - x‖ ^ 2 =
      -(v * A z + (1 - v) * A x) * ‖r‖ ^ 2 := by
    rw [hdist, hδ2]
    field_simp [hε.ne', hv.ne', (sub_pos.mpr hv1).ne']
    <;> ring
  have hexp :
      (Real.exp (-(A z / (ε ^ 2 * (1 - v))) * ‖z - x‖ ^ 2) : ℂ) *
        (Real.exp (-(A x / (ε ^ 2 * v)) * ‖z - x‖ ^ 2) : ℂ) =
      (chartHeatNormalizedDiagonalExponential (A x) (A z) v r : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, hexponent]
    rfl
  have hB : ((ε ^ 2 * v : ℝ) : ℂ) *
      chartHeatFirstDiagonalAmplitude A H (ε ^ 2 * v) x z =
      ((A z - A x : ℝ) : ℂ) * ((-1 + A x * (1 - v) * ‖r‖ ^ 2 : ℝ) : ℂ) +
        (δ : ℂ) * (A x : ℂ) * chartHeatLogMetricDerivative H z * r := by
    unfold chartHeatFirstDiagonalAmplitude
    rw [hdist, hdz, hδ2, Complex.real_smul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hε.ne', Complex.ofReal_ne_zero.mpr hv.ne']
    <;> ring
  have hvC : (1 : ℂ) - (v : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hv1).ne'
  have hcoeff : ((ε ^ 2 * δ ^ 2 : ℝ) : ℂ) *
      ((Real.pi ^ 2 * (ε ^ 2 * (1 - v)) * (ε ^ 2 * v) * H x : ℝ) : ℂ)⁻¹ =
      ((Real.pi ^ 2 * H x : ℝ) : ℂ)⁻¹ := by
    rw [hδ2]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      Complex.ofReal_ne_zero.mpr hε.ne', Complex.ofReal_ne_zero.mpr hv.ne',
      hvC, Complex.ofReal_ne_zero.mpr hHx.ne']
    <;> ring
  rw [Complex.ofReal_inv]
  change (ε ^ 2 * δ ^ 2) •
      chartHeatFirstDiagonalDensity A H (ε ^ 2 * (1 - v)) (ε ^ 2 * v) x z = _
  rw [chartHeatFirstDiagonalDensity_formula hu hs x z hAx hHx hAz hHz hH,
    Complex.real_smul]
  calc
    _ = (((ε ^ 2 * δ ^ 2 : ℝ) : ℂ) *
          ((Real.pi ^ 2 * (ε ^ 2 * (1 - v)) * (ε ^ 2 * v) * H x : ℝ) : ℂ)⁻¹) *
        chartHeatFirstDiagonalAmplitude A H (ε ^ 2 * v) x z *
        ((Real.exp (-(A z / (ε ^ 2 * (1 - v))) * ‖z - x‖ ^ 2) : ℂ) *
          (Real.exp (-(A x / (ε ^ 2 * v)) * ‖z - x‖ ^ 2) : ℂ)) := by ring
    _ = ((Real.pi ^ 2 * H x : ℝ) : ℂ)⁻¹ *
        chartHeatFirstDiagonalAmplitude A H (ε ^ 2 * v) x z *
          (chartHeatNormalizedDiagonalExponential (A x) (A z) v r : ℂ) := by
      rw [hcoeff, hexp]
    _ = ((Real.pi ^ 2 * H x * ε ^ 2 * v : ℝ) : ℂ)⁻¹ *
        (((ε ^ 2 * v : ℝ) : ℂ) * chartHeatFirstDiagonalAmplitude A H (ε ^ 2 * v) x z) *
          (chartHeatNormalizedDiagonalExponential (A x) (A z) v r : ℂ) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
        Complex.ofReal_ne_zero.mpr hε.ne', Complex.ofReal_ne_zero.mpr hv.ne',
        Complex.ofReal_ne_zero.mpr hHx.ne']
      <;> ring
    _ = _ := by
      rw [hB]
      exact mul_assoc _ _ _

end ArithCoh.Archimedean
