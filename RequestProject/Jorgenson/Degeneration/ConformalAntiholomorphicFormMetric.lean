module
public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphic
public import RequestProject.Jorgenson.Degeneration.ConformalAtlasMetric
public import RequestProject.Archimedean.ChartForms

/-! The actual anti-holomorphic one-form metric from its two orthonormal
real tangent vectors. The factor2 is computed by evaluating the literal form. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Archimedean

def unitReal (ρ : ℝ) : ℂ := (1 / Real.sqrt ρ : ℝ)
def unitImag (ρ : ℝ) : ℂ := unitReal ρ * Complex.I

theorem unitReal_normSq {ρ : ℝ} (hρ : 0 < ρ) :
    ρ * Complex.normSq (unitReal ρ) = 1 := by
  simp only [unitReal,Complex.normSq_ofReal]
  have hs := Real.sq_sqrt hρ.le
  field_simp [(Real.sqrt_pos.mpr hρ).ne']
  nlinarith [hs]

theorem unitImag_normSq {ρ : ℝ} (hρ : 0 < ρ) :
    ρ * Complex.normSq (unitImag ρ) = 1 := by
  simpa only [unitImag,Complex.normSq_mul,Complex.normSq_I,mul_one] using unitReal_normSq hρ

theorem unitReal_unitImag_orthogonal (ρ : ℝ) :
    ρ * (star (unitReal ρ) * unitImag ρ).re = 0 := by
  simp [unitReal,unitImag,Complex.mul_re,Complex.mul_im]

theorem unitFrame_expansion {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    z = ((Real.sqrt ρ * z.re : ℝ) : ℂ) * unitReal ρ +
      ((Real.sqrt ρ * z.im : ℝ) : ℂ) * unitImag ρ := by
  have hs : (Real.sqrt ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ).ne'
  symm
  calc
    _ = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
      unfold unitImag unitReal
      push_cast
      field_simp
    _ = z := Complex.re_add_im z

def formMetricNormSq (ρ H : ℝ) (F : ℂ →L[ℝ] ℂ) : ℝ :=
  H * (‖F (unitReal ρ)‖ ^ 2 + ‖F (unitImag ρ)‖ ^ 2)

theorem form01_metricNormSq {ρ : ℝ} (hρ : 0 < ρ) (H : ℝ) (c : ℂ) :
    formMetricNormSq ρ H (form01 c) = 2 * H / ρ * ‖c‖ ^ 2 := by
  have hu := unitReal_normSq hρ
  have hv := unitImag_normSq hρ
  rw [Complex.normSq_eq_norm_sq] at hu hv
  unfold formMetricNormSq
  have he (v : ℂ) : ‖form01 c v‖ ^ 2 = ‖c‖ ^ 2 * ‖v‖ ^ 2 := by
    simp only [form01,ContinuousLinearMap.smul_apply,dbarz_apply,smul_eq_mul,norm_mul,norm_star,mul_pow]
  rw [he,he]
  field_simp [hρ.ne']
  linear_combination (H * ‖c‖ ^ 2) * hu + (H * ‖c‖ ^ 2) * hv

end ArithCoh.Jorgenson.Degeneration.Conformal
