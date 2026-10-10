module

public import RequestProject.Archimedean.ChartHeatGaussianKernelEnvelope
public import RequestProject.Archimedean.ChartHeatSecondGaussianEnergy
public import RequestProject.Archimedean.HeatKernelSecondTimeProduct

/-! The full joint majorant for the actual second-correction remainder is
absolutely integrable before any change of integration order. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

def chartHeatSecondGaussianBase (c t : ℝ) (p q : ℂ) : ℂ :=
  ((t⁻¹ : ℝ) : ℂ) * (Real.exp (-c * ‖p - q‖ ^ 2 / t) : ℂ)

def chartHeatSecondGaussianResidual (c t : ℝ) (p q : ℂ) : ℂ :=
  chartHeatSecondGaussianBase c t p q / (Real.sqrt t : ℂ)

def chartHeatSecondUnitProductMeasure : Measure ((ℝ × ℝ) × (ℂ × ℂ)) :=
  ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod
    ((volume : Measure ℂ).prod volume)

def chartHeatSecondGaussianMajorant (c : ℝ) (z : (ℝ × ℝ) × (ℂ × ℂ)) : ℝ :=
  ‖measureHeatSecondProduct (chartHeatSecondGaussianBase c)
    (chartHeatSecondGaussianResidual c) 1 0 0 z‖

theorem chartHeatSecondGaussian_envelopes {c T : ℝ} (hc : 0 < c) :
    MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatSecondGaussianBase c)
        (fun _ => 1 + Real.pi / c) T ∧
      MeasureHeatKernelEnvelope (volume : Measure ℂ) (chartHeatSecondGaussianResidual c)
        (fun t => (1 + Real.pi / c) / Real.sqrt t) T := by
  have hbase := chartHeatGaussianPlaneKernelEnvelope (T := T) (b := fun _ => 1) hc
    (show Measurable (fun z : ℝ × ℂ × ℂ => chartHeatSecondGaussianBase c z.1 z.2.1 z.2.2) from by
      unfold chartHeatSecondGaussianBase
      fun_prop)
    (fun _ _ _ => zero_le_one)
    (show ∀ t, 0 < t → t ≤ T → ∀ p q,
      ‖chartHeatSecondGaussianBase c t p q‖ ≤ 1 / t * Real.exp (-c * ‖p - q‖ ^ 2 / t) from by
      intro t ht htT p q
      simp only [chartHeatSecondGaussianBase, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, abs_of_pos ht, abs_of_pos (Real.exp_pos _), one_div, le_refl])
  have hres := chartHeatGaussianPlaneKernelEnvelope (T := T) (b := fun t => 1 / Real.sqrt t) hc
    (show Measurable (fun z : ℝ × ℂ × ℂ => chartHeatSecondGaussianResidual c z.1 z.2.1 z.2.2) from by
      unfold chartHeatSecondGaussianResidual chartHeatSecondGaussianBase
      fun_prop)
    (fun t _ _ => by positivity)
    (show ∀ t, 0 < t → t ≤ T → ∀ p q,
      ‖chartHeatSecondGaussianResidual c t p q‖ ≤
        (1 / Real.sqrt t) / t * Real.exp (-c * ‖p - q‖ ^ 2 / t) from by
      intro t ht htT p q
      simp only [chartHeatSecondGaussianResidual, chartHeatSecondGaussianBase, norm_div,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos ht, abs_of_nonneg (Real.sqrt_nonneg t), abs_of_pos (Real.exp_pos _)]
      exact le_of_eq (by ring))
  constructor
  · simpa only [mul_one] using hbase
  · simpa only [mul_one_div] using hres

theorem integrable_chartHeatSecondGaussianMajorant {c : ℝ} (hc : 0 < c) :
    Integrable (chartHeatSecondGaussianMajorant c) chartHeatSecondUnitProductMeasure := by
  obtain ⟨hQ, hJ⟩ := chartHeatSecondGaussian_envelopes (T := 1) hc
  exact (integrable_measureHeatSecondProduct (volume : Measure ℂ)
    hQ hJ (by positivity) zero_lt_one le_rfl (0 : ℂ) 0).norm

/-- Literal denominator and common-energy formula on the time simplex. -/
theorem chartHeatSecondGaussianMajorant_formula (c : ℝ) {s r : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) s) (p q : ℂ) :
    chartHeatSecondGaussianMajorant c ((s, r), (p, q)) =
      Real.exp (-c * chartHeatSecondGaussianEnergy (1 - s) (s - r) r p q) /
        ((1 - s) * (s - r) * r * Real.sqrt (s - r) * Real.sqrt r) := by
  have hu : 0 < 1 - s := sub_pos.mpr hs.2
  have hv : 0 < s - r := sub_pos.mpr hr.2
  have hw : 0 < r := hr.1
  simp only [chartHeatSecondGaussianMajorant, measureHeatSecondProduct, if_pos hr.2,
    chartHeatSecondGaussianResidual, chartHeatSecondGaussianBase,
    norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    zero_sub, norm_neg, sub_zero, abs_of_pos hu, abs_of_pos hv, abs_of_pos hw,
    abs_of_nonneg (Real.sqrt_nonneg (s-r)), abs_of_nonneg (Real.sqrt_nonneg r),
    abs_of_pos (Real.exp_pos _)]
  calc
    _ = (Real.exp (-c * ‖p‖ ^ 2 / (1-s)) *
        Real.exp (-c * ‖p-q‖ ^ 2 / (s-r)) * Real.exp (-c * ‖q‖ ^ 2 / r)) /
        ((1-s) * (s-r) * r * Real.sqrt (s-r) * Real.sqrt r) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      unfold chartHeatSecondGaussianEnergy
      ring

end ArithCoh.Archimedean
