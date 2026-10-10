module

public import RequestProject.Archimedean.ChartHeatLogMetricDerivative
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Tactic.Ring

/-! Fresh reconstruction of the actual endpoint-normalized numerator and its
finite metric jets. These definitions do not assume a heat expansion. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

def chartHeatNormalizedDiagonalExponential (a b v : ℝ) (r : ℂ) : ℝ :=
  Real.exp (-(v * b + (1 - v) * a) * ‖r‖ ^ 2)

def chartHeatNormalizedAmplitudeLinearJet (A H : ℂ → ℝ)
    (x : ℂ) (v : ℝ) (r : ℂ) : ℂ :=
  (fderiv ℝ A x r : ℂ) * ((-1 + A x * (1 - v) * ‖r‖ ^ 2 : ℝ) : ℂ) +
    (A x : ℂ) * chartHeatLogMetricDerivative H x * r

def chartHeatNormalizedAmplitudeQuadraticJet (A H : ℂ → ℝ)
    (x : ℂ) (v : ℝ) (r : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ A) x r r : ℂ) *
      ((-1 + A x * (1 - v) * ‖r‖ ^ 2 : ℝ) : ℂ) +
    (A x : ℂ) * fderiv ℝ (chartHeatLogMetricDerivative H) x r * r

def chartHeatNormalizedExponentialLinearJet (A : ℂ → ℝ)
    (x : ℂ) (v : ℝ) (r : ℂ) : ℂ :=
  ((-v * fderiv ℝ A x r * ‖r‖ ^ 2 : ℝ) : ℂ) *
    (chartHeatNormalizedDiagonalExponential (A x) (A x) v r : ℂ)

def chartHeatNormalizedDiagonalLinearJet (A H : ℂ → ℝ)
    (x : ℂ) (v : ℝ) (r : ℂ) : ℂ :=
  chartHeatNormalizedAmplitudeLinearJet A H x v r *
    (chartHeatNormalizedDiagonalExponential (A x) (A x) v r : ℂ)

def chartHeatNormalizedDiagonalQuadraticJet (A H : ℂ → ℝ)
    (x : ℂ) (v : ℝ) (r : ℂ) : ℂ :=
  chartHeatNormalizedAmplitudeQuadraticJet A H x v r *
      (chartHeatNormalizedDiagonalExponential (A x) (A x) v r : ℂ) +
    chartHeatNormalizedAmplitudeLinearJet A H x v r *
      chartHeatNormalizedExponentialLinearJet A x v r

def chartHeatNormalizedDiagonalNumerator (A H : ℂ → ℝ)
    (x : ℂ) (v : ℝ) (r : ℂ) (δ : ℝ) : ℂ :=
  (((A (x + δ • r) - A x : ℝ) : ℂ) *
      ((-1 + A x * (1 - v) * ‖r‖ ^ 2 : ℝ) : ℂ) +
    (δ : ℂ) * (A x : ℂ) * chartHeatLogMetricDerivative H (x + δ • r) * r) *
      (chartHeatNormalizedDiagonalExponential (A x) (A (x + δ • r)) v r : ℂ)

def chartHeatFirstDiagonalConstantNormalized (A H : ℂ → ℝ) (x : ℂ) : ℂ :=
  ∫ v in Ioo (0 : ℝ) 1, ∫ r : ℂ,
    (((1 - v) / (Real.pi ^ 2 * H x) : ℝ) : ℂ) *
      chartHeatNormalizedDiagonalQuadraticJet A H x v r

theorem chartHeatNormalizedDiagonalNumerator_zero (A H : ℂ → ℝ)
    (x : ℂ) (v : ℝ) (r : ℂ) :
    chartHeatNormalizedDiagonalNumerator A H x v r 0 = 0 := by
  simp [chartHeatNormalizedDiagonalNumerator]

theorem chartHeatNormalizedDiagonalLinearJet_neg (A H : ℂ → ℝ)
    (x : ℂ) (v : ℝ) (r : ℂ) :
    chartHeatNormalizedDiagonalLinearJet A H x v (-r) =
      -chartHeatNormalizedDiagonalLinearJet A H x v r := by
  simp [chartHeatNormalizedDiagonalLinearJet, chartHeatNormalizedAmplitudeLinearJet,
    chartHeatNormalizedDiagonalExponential] <;> ring

theorem chartHeatNormalizedDiagonalQuadraticJet_neg (A H : ℂ → ℝ)
    (x : ℂ) (v : ℝ) (r : ℂ) :
    chartHeatNormalizedDiagonalQuadraticJet A H x v (-r) =
      chartHeatNormalizedDiagonalQuadraticJet A H x v r := by
  simp [chartHeatNormalizedDiagonalQuadraticJet, chartHeatNormalizedAmplitudeQuadraticJet,
    chartHeatNormalizedAmplitudeLinearJet, chartHeatNormalizedExponentialLinearJet,
    chartHeatNormalizedDiagonalExponential] <;> ring

end ArithCoh.Archimedean
