module

public import RequestProject.Archimedean.ChartHeatSecondOuterContraction
public import RequestProject.Archimedean.ChartHeatGaussianTranslatedResidual

/-! Identification of the conditioned amplitude with the actual inner
frozen residual integral. Translation preserves genuine Lebesgue integrability;
the scalar moments are the proved translated linear and cubic moments. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

theorem chartHeatSecondConditionedMetricAmplitude_eq_inner
    {A H : ℂ → ℝ} {x : ℂ} (ha : 0 < A x) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (e : ℂ) :
    Integrable (fun d : ℂ => chartHeatSecondLinearAmplitude A H x v (d+e) e *
      (Real.exp (-(A x*(u+v)/(u*v)) * ‖d+(v/(u+v)) • e‖^2) : ℂ)) ∧
    (∫ d : ℂ, chartHeatSecondLinearAmplitude A H x v (d+e) e *
      (Real.exp (-(A x*(u+v)/(u*v)) * ‖d+(v/(u+v)) • e‖^2) : ℂ)) =
      chartHeatSecondConditionedMetricAmplitude A H x u v e := by
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (fderiv ℝ A x)
  let D : ℂ := chartHeatLogMetricDerivative H x
  let rate : ℝ := A x*(u+v)/(u*v)
  let m : ℂ := (-(v/(u+v))) • e
  let T (z : ℂ) :=
    (L (z+m) * ((-1/v + A x*‖z+m‖^2/v^2 : ℝ) : ℂ) +
      ((A x/v : ℝ) : ℂ)*D*(z+m)) * (Real.exp (-rate*‖z‖^2) : ℂ)
  let F (d : ℂ) := chartHeatSecondLinearAmplitude A H x v (d+e) e *
    (Real.exp (-rate*‖d+(v/(u+v)) • e‖^2) : ℂ)
  have hrate : 0 < rate := div_pos (mul_pos ha (add_pos hu hv)) (mul_pos hu hv)
  have hmom := chartHeatGaussian_translated_residual_moment hrate (A x) v L D m
  have hT : Integrable T := hmom.1
  have hcenter (z : ℂ) : z+m+(v/(u+v)) • e = z := by
    simp [m, neg_smul, add_assoc]
  have hshift (z : ℂ) : F (z+m) = T z := by
    dsimp only [F, T]
    rw [hcenter]
    simp only [chartHeatSecondLinearAmplitude, add_sub_cancel_right]
    dsimp [L, D]
    push_cast
    ring
  have hF : Integrable F := (hT.comp_add_right (-m)).congr
    (Filter.Eventually.of_forall fun d => by
      have h : F d = T (d-m) := by
        simpa only [sub_add_cancel] using hshift (d-m)
      simpa only [sub_eq_add_neg] using h.symm)
  have hmNorm : ‖m‖^2 = (v/(u+v))^2*‖e‖^2 := by
    simp only [m, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  have hmNormC : (‖m‖ : ℂ)^2 = (v/(u+v) : ℂ)^2*(‖e‖ : ℂ)^2 := by
    exact_mod_cast hmNorm
  have hLm : L m = (-(v/(u+v)) : ℂ)*L e := by
    dsimp only [m]
    rw [map_smul, Complex.real_smul]
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_add]
  have hmC : m = (-(v/(u+v)) : ℂ)*e := by
    dsimp only [m]
    rw [Complex.real_smul]
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_add]
  refine ⟨hF, ?_⟩
  change (∫ d : ℂ, F d) = _
  calc
    _ = ∫ z : ℂ, F (z+m) := (integral_add_right_eq_self F m).symm
    _ = ∫ z : ℂ, T z := integral_congr_ae (Filter.Eventually.of_forall hshift)
    _ = _ := by
      change (∫ z : ℂ, T z) = _
      rw [hmom.2, hmNormC, hLm, hmC]
      dsimp [rate, L, D, chartHeatSecondConditionedMetricAmplitude]
      push_cast
      have haC : (A x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
      have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
      have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
      have hbC : (u : ℂ)+(v : ℂ) ≠ 0 := by exact_mod_cast (add_pos hu hv).ne'
      field_simp [haC, huC, hvC, hbC]
      ring

end ArithCoh.Archimedean
