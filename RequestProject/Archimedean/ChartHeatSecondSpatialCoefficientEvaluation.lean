module

public import RequestProject.Archimedean.ChartHeatSecondInnerContraction
public import RequestProject.Archimedean.ChartHeatSecondFrozenDensityIdentity
public import RequestProject.Archimedean.ChartHeatSecondGaussianConditioning
public import RequestProject.Archimedean.ChartHeatFirstCoefficientEvaluation

/-! Actual double-spatial coefficient evaluation. Absolute integrability is
produced from the genuine frozen kernel envelopes before invoking Fubini.
The plane translation and Gaussian conditioning are identities of the
original frozen density, rather than supplied rearrangement hypotheses. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem chartHeatSecondFrozenMetricDensity_spatial_integrable
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) {x : ℂ} (hx : x ∈ closedBall z₀ R)
    {s r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) s) :
    Integrable (fun z : ℂ × ℂ =>
      chartHeatSecondFrozenMetricDensity A H x (1-s) (s-r) r z.1 z.2)
      ((volume : Measure ℂ).prod volume) := by
  obtain ⟨B,hB,C,hC,henv⟩ := exists_chartHeatSecondFrozenEnvelopes hA hH hApos hHpos hKΩ
  obtain ⟨hQ,hJ⟩ := henv x hx 1
  have hi := integrable_measureHeatSecondSpatialProduct (volume : Measure ℂ)
    hQ hJ le_rfl hs hr (0 : ℂ) 0
  apply (hi.const_mul ((((A x*H x)^2 : ℝ) : ℂ))).congr
  filter_upwards [] with z
  exact chartHeatSecondFrozenProduct_density A H x (hApos x (hKΩ hx)).ne'
    (hHpos x (hKΩ hx)).ne' (sub_pos.mpr hs.2).ne' (sub_pos.mpr hr.2).ne' hr.1.ne' z.1 z.2

theorem integral_chartHeatSecondFrozenMetricDensity_spatial
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) {x : ℂ} (hx : x ∈ closedBall z₀ R)
    {s r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) s) :
    (∫ z : ℂ × ℂ, chartHeatSecondFrozenMetricDensity A H x (1-s) (s-r) r z.1 z.2
      ∂((volume : Measure ℂ).prod volume)) =
    ((1/(Real.pi*H x*(A x)^2) : ℝ) : ℂ) *
      (((-(2*(1-s)-1+6*(s-r)*r)/(2*A x) : ℝ) : ℂ) *
        (chartHeatMetricJetGradientSquare A x : ℂ) -
        ((1-s : ℝ) : ℂ)*chartHeatLogMetricDerivative H x*(2*chartHeatMetricJetDbar A x)) := by
  have ha := hApos x (hKΩ hx)
  have hh := hHpos x (hKΩ hx)
  have hu : 0 < 1-s := sub_pos.mpr hs.2
  have hv : 0 < s-r := sub_pos.mpr hr.2
  have hw : 0 < r := hr.1
  have hsum : (1-s)+(s-r)+r=1 := by ring
  have hi := chartHeatSecondFrozenMetricDensity_spatial_integrable hA hH hApos hHpos hKΩ hx hs hr
  let c : ℂ := (((Real.pi^3*H x*(1-s)*(s-r)*r)⁻¹ : ℝ) : ℂ)
  have hinner (q : ℂ) :
      (∫ p : ℂ, chartHeatSecondFrozenMetricDensity A H x (1-s) (s-r) r p q) =
      c*(chartHeatSecondConditionedMetricAmplitude A H x (1-s) (s-r) q *
        chartHeatSecondLinearAmplitude A H x r q 0 *
          (Real.exp (-(A x/(r*((1-s)+(s-r))))*‖q‖^2) : ℂ)) := by
    calc
      _ = ∫ d : ℂ, chartHeatSecondFrozenMetricDensity A H x (1-s) (s-r) r (d+q) q :=
        (integral_add_right_eq_self
          (fun p : ℂ => chartHeatSecondFrozenMetricDensity A H x (1-s) (s-r) r p q) q).symm
      _ = ∫ d : ℂ, c*
          ((chartHeatSecondLinearAmplitude A H x (s-r) (d+q) q *
            (Real.exp (-(A x*((1-s)+(s-r))/((1-s)*(s-r))) *
              ‖d+((s-r)/((1-s)+(s-r))) • q‖^2) : ℂ)) *
          chartHeatSecondLinearAmplitude A H x r q 0 *
            (Real.exp (-(A x/(r*((1-s)+(s-r))))*‖q‖^2) : ℂ)) := by
        apply integral_congr_ae
        filter_upwards [] with d
        unfold chartHeatSecondFrozenMetricDensity chartHeatSecondFrozenNumerator
        rw [chartHeatSecondGaussianExponential_conditioning hu hv hw hsum]
        dsimp only [c]
        push_cast
        ring
      _ = c*((∫ d : ℂ, chartHeatSecondLinearAmplitude A H x (s-r) (d+q) q *
            (Real.exp (-(A x*((1-s)+(s-r))/((1-s)*(s-r))) *
              ‖d+((s-r)/((1-s)+(s-r))) • q‖^2) : ℂ)) *
          chartHeatSecondLinearAmplitude A H x r q 0 *
            (Real.exp (-(A x/(r*((1-s)+(s-r))))*‖q‖^2) : ℂ)) := by
        simp only [integral_const_mul, integral_mul_const]
      _ = _ := by rw [(chartHeatSecondConditionedMetricAmplitude_eq_inner ha hu hv q).2]
  calc
    _ = ∫ q : ℂ, ∫ p : ℂ, chartHeatSecondFrozenMetricDensity A H x (1-s) (s-r) r p q :=
      integral_prod_symm _ hi
    _ = c*(∫ q : ℂ, chartHeatSecondConditionedMetricAmplitude A H x (1-s) (s-r) q *
        chartHeatSecondLinearAmplitude A H x r q 0 *
          (Real.exp (-(A x/(r*((1-s)+(s-r))))*‖q‖^2) : ℂ)) := by
      simp_rw [hinner]
      exact integral_const_mul _ _
    _ = _ := by
      rw [(chartHeatSecondConditionedMetricAmplitude_outer_moment ha hu hv hw hsum).2]
      dsimp [c, chartHeatMetricJetGradientSquare, chartHeatMetricJetDbar]
      push_cast
      have haC : (A x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have hhC : (H x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have huC : (1 : ℂ)-(s : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      have hvC : (s : ℂ)-(r : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
      have hwC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
      field_simp [haC,hhC,hpiC,huC,hvC,hwC]
      <;> ring

end ArithCoh.Archimedean
