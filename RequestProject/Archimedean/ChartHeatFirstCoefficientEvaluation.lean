module

public import RequestProject.Archimedean.ChartHeatFirstCoefficientGaussianEvaluation
public import RequestProject.Archimedean.ChartHeatFirstCoefficientTimeMoments

/-! Source preparation: evaluation of the actual normalized positive first
correction. The corrected heat kernel contains its negative. This is a local
metric-jet calculation; it asserts no comparison with the global heat kernel. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

/-- Real coordinate trace of the Hessian. -/
def chartHeatMetricJetLaplacian (A : ℂ → ℝ) (x : ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ A) x 1 1 + fderiv ℝ (fderiv ℝ A) x Complex.I Complex.I

/-- Real coordinate squared gradient. -/
def chartHeatMetricJetGradientSquare (A : ℂ → ℝ) (x : ℂ) : ℝ :=
  (fderiv ℝ A x 1)^2 + (fderiv ℝ A x Complex.I)^2

/-- The antiholomorphic first jet of a real coefficient. -/
def chartHeatMetricJetDbar (A : ℂ → ℝ) (x : ℂ) : ℂ :=
  ((fderiv ℝ A x 1 : ℂ) + Complex.I * (fderiv ℝ A x Complex.I : ℂ)) / 2

/-- The antiholomorphic first jet of D_H = (partial H)/H. -/
def chartHeatLogMetricJetDbar (H : ℂ → ℝ) (x : ℂ) : ℂ :=
  (fderiv ℝ (chartHeatLogMetricDerivative H) x 1 +
    Complex.I * fderiv ℝ (chartHeatLogMetricDerivative H) x Complex.I) / 2

/-- Exact evaluation of c₁, the constant term in the positive Q₀*R correction. -/
theorem chartHeatFirstDiagonalConstantNormalized_eq_metric_jets
    {A H : ℂ → ℝ} {x : ℂ} (hA : 0 < A x) (hH : 0 < H x) :
    chartHeatFirstDiagonalConstantNormalized A H x =
      (chartHeatMetricJetLaplacian A x : ℂ) /
        ((24 * Real.pi * (A x)^2 * H x : ℝ) : ℂ) +
      chartHeatLogMetricJetDbar H x / ((2 * Real.pi * A x * H x : ℝ) : ℂ) -
      (chartHeatMetricJetGradientSquare A x : ℂ) /
        ((12 * Real.pi * (A x)^3 * H x : ℝ) : ℂ) -
      chartHeatLogMetricDerivative H x * chartHeatMetricJetDbar A x /
        ((3 * Real.pi * (A x)^2 * H x : ℝ) : ℂ) := by
  let P : ℂ := (chartHeatMetricJetLaplacian A x : ℂ)
  let N : ℂ := 2 * chartHeatLogMetricJetDbar H x
  let S : ℂ := (chartHeatMetricJetGradientSquare A x : ℂ)
  let Z : ℂ := 2 * chartHeatMetricJetDbar A x
  let D : ℂ := chartHeatLogMetricDerivative H x
  let spatial (v : ℝ) : ℂ :=
    ((Real.pi*(1-2*v)/(4*(A x)^2) : ℝ) : ℂ) * P +
    ((Real.pi/(2*A x) : ℝ) : ℂ) * N +
    ((Real.pi*v*(-2+3*v)/(A x)^3 : ℝ) : ℂ) * S +
    ((-Real.pi*v/(A x)^2 : ℝ) : ℂ) * D * Z
  have hN : N = fderiv ℝ (chartHeatLogMetricDerivative H) x 1 +
      Complex.I * fderiv ℝ (chartHeatLogMetricDerivative H) x Complex.I := by
    dsimp [N, chartHeatLogMetricJetDbar]
    ring
  have hZ : Z = (fderiv ℝ A x 1 : ℂ) +
      Complex.I * (fderiv ℝ A x Complex.I : ℂ) := by
    dsimp [Z, chartHeatMetricJetDbar]
    ring
  have hspatial (v : ℝ) :
      (∫ r : ℂ, chartHeatNormalizedDiagonalQuadraticJet A H x v r) = spatial v := by
    simpa only [spatial, hN, hZ, P, S, D, chartHeatMetricJetLaplacian,
      chartHeatMetricJetGradientSquare] using
      integral_chartHeatNormalizedDiagonalQuadraticJet (H := H) hA v
  let b : ℂ := P / ((4*Real.pi*(A x)^2*H x : ℝ) : ℂ)
  let d : ℂ := N / ((2*Real.pi*A x*H x : ℝ) : ℂ)
  let g : ℂ := S / ((Real.pi*(A x)^3*H x : ℝ) : ℂ)
  let e : ℂ := -D * Z / ((Real.pi*(A x)^2*H x : ℝ) : ℂ)
  have haC : (A x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hhC : (H x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcoeff (v : ℝ) : (((1-v)/(Real.pi^2*H x) : ℝ) : ℂ) * spatial v =
      (((1-v)*(1-2*v) : ℝ) : ℂ) * b + (((1-v) : ℝ) : ℂ) * d +
      (((1-v)*v*(-2+3*v) : ℝ) : ℂ) * g + (((1-v)*v : ℝ) : ℂ) * e := by
    dsimp only [spatial, b, d, g, e]
    push_cast
    field_simp [haC, hhC, hpiC]
  unfold chartHeatFirstDiagonalConstantNormalized
  simp_rw [integral_const_mul, hspatial, hcoeff]
  rw [integral_chartHeatTime_first_coefficient]
  dsimp only [b, d, g, e, P, N, S, Z, D]
  push_cast
  field_simp [haC, hhC, hpiC]
  ring

end ArithCoh.Archimedean
