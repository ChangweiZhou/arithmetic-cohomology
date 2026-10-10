module

public import RequestProject.Archimedean.ChartHeatSecondResidualProductMoments
public import RequestProject.Archimedean.ChartHeatSecondAmplitudeVariation
public import Mathlib.Tactic.Linarith

/-! The actual outer residual contraction after the first Gaussian has been
conditioned. Its input is the explicit conditioned metric amplitude, not
assumed moment values or an assumed heat coefficient. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

/-- The literal metric amplitude obtained by conditioning the first residual.
Its identification with the inner integral uses the translated-cubic producer. -/
def chartHeatSecondConditionedMetricAmplitude (A H : ℂ → ℝ) (x : ℂ)
    (u v : ℝ) (e : ℂ) : ℂ :=
  ((Real.pi / (A x * (u+v) / (u*v)) : ℝ) : ℂ) *
    ((fderiv ℝ A x e : ℂ) *
      (((v-u)/(u+v)^2 - A x*v*‖e‖^2/(u+v)^3 : ℝ) : ℂ) -
      ((A x/(u+v) : ℝ) : ℂ) * chartHeatLogMetricDerivative H x * e)

/-- The remaining single-plane integral in the second correction, evaluated
using the actual weighted quadratic moments through degree six. -/
theorem chartHeatSecondConditionedMetricAmplitude_outer_moment
    {A H : ℂ → ℝ} {x : ℂ} (ha : 0 < A x) {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hsum : u+v+w=1) :
    Integrable (fun e : ℂ => chartHeatSecondConditionedMetricAmplitude A H x u v e *
      chartHeatSecondLinearAmplitude A H x w e 0 *
        (Real.exp (-(A x/(w*(u+v))) * ‖e‖^2) : ℂ)) ∧
    (∫ e : ℂ, chartHeatSecondConditionedMetricAmplitude A H x u v e *
      chartHeatSecondLinearAmplitude A H x w e 0 *
        (Real.exp (-(A x/(w*(u+v))) * ‖e‖^2) : ℂ)) =
      ((Real.pi^2*u*v*w/(A x)^2 : ℝ) : ℂ) *
        (((( -(2*u-1+6*v*w)/(2*A x) : ℝ) : ℂ) *
          (((fderiv ℝ A x 1)^2+(fderiv ℝ A x Complex.I)^2 : ℝ) : ℂ)) -
        (u : ℂ) * chartHeatLogMetricDerivative H x *
          ((fderiv ℝ A x 1 : ℂ) + Complex.I * (fderiv ℝ A x Complex.I : ℂ))) := by
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (fderiv ℝ A x)
  let D : ℂ := chartHeatLogMetricDerivative H x
  let k : ℝ := A x/(w*(u+v))
  let m : ℂ := ((Real.pi/(A x*(u+v)/(u*v)) : ℝ) : ℂ)
  let c₀ : ℂ := (((v-u)/(u+v)^2 : ℝ) : ℂ)
  let c₁ : ℂ := ((-A x*v/(u+v)^3 : ℝ) : ℂ)
  let c₂ : ℂ := ((-A x/(u+v) : ℝ) : ℂ) * D
  let d₀ : ℂ := ((-1/w : ℝ) : ℂ)
  let d₁ : ℂ := ((A x/w^2 : ℝ) : ℂ)
  let d₂ : ℂ := ((A x/w : ℝ) : ℂ) * D
  have hk : 0 < k := div_pos ha (mul_pos hw (add_pos hu hv))
  have hmom := chartHeatSecondRadialLinearProduct_moment hk L c₀ c₁ c₂ d₀ d₁ d₂
  have heq (e : ℂ) : chartHeatSecondConditionedMetricAmplitude A H x u v e *
      chartHeatSecondLinearAmplitude A H x w e 0 *
        (Real.exp (-(A x/(w*(u+v))) * ‖e‖^2) : ℂ) =
      m * chartHeatSecondRadialLinearProduct L c₀ c₁ c₂ d₀ d₁ d₂ k e := by
    dsimp [chartHeatSecondConditionedMetricAmplitude, chartHeatSecondLinearAmplitude,
      chartHeatSecondRadialLinearProduct, L, D, k, m, c₀, c₁, c₂, d₀, d₁, d₂]
    simp only [sub_zero]
    push_cast
    ring
  refine ⟨(hmom.1.const_mul m).congr
    (Filter.Eventually.of_forall fun e => (heq e).symm), ?_⟩
  simp_rw [heq]
  rw [integral_const_mul, hmom.2]
  dsimp [L, D, k, m, c₀, c₁, c₂, d₀, d₁, d₂]
  push_cast
  have haC : (A x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hbC : (u : ℂ)+(v : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos hu hv).ne'
  have hw_eq : w = 1-u-v := by linarith only [hsum]
  field_simp [haC, huC, hvC, hwC, hbC]
  rw [hw_eq]
  push_cast
  ring

end ArithCoh.Archimedean
