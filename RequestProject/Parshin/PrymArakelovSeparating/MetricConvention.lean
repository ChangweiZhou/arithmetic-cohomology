import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace ArithCoh.Parshin.PrymArakelovSeparating

/-- Squared omega^2 metric times the unrenormalized residual-area density.
Here h is the squared norm of dz. -/
def residualQuadraticDensity (f : ℂ) (h : ℝ) : ℝ := ‖f‖^2*h^2*h⁻¹

theorem residual_density_cancellation (f : ℂ) (h : ℝ) (hh : h≠0) :
    residualQuadraticDensity f h=‖f‖^2*h := by
  unfold residualQuadraticDensity
  field_simp

/-- A one-form has a conformally invariant Hodge density: both metric
factors cancel. This explains why the source uses its existing convention. -/
def residualOneFormDensity (f : ℂ) (h : ℝ) : ℝ := ‖f‖^2*h*h⁻¹

theorem residual_one_form_cancellation (f : ℂ) (h : ℝ) (hh : h≠0) :
    residualOneFormDensity f h=‖f‖^2 := by
  simp [residualOneFormDensity,hh]

/-- The inner-product density, with precisely one surviving metric factor. -/
def residualGramDensity (f g : ℂ) (h : ℝ) : ℂ :=
  star f*g*(h:ℂ)^2*(h:ℂ)⁻¹

theorem residual_gram_density_cancellation (f g : ℂ) (h : ℝ) (hh : h≠0) :
    residualGramDensity f g h=star f*g*(h:ℂ) := by
  unfold residualGramDensity
  have hc : (h:ℂ)≠0 := by exact_mod_cast hh
  field_simp

theorem residual_gram_integral_cancellation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℂ) (h : X → ℝ)
    (hh : ∀ᵐ x ∂μ, h x≠0) :
    (∫ x, residualGramDensity (f x) (g x) (h x) ∂μ)=
      ∫ x, star (f x)*g x*(h x:ℂ) ∂μ := by
  apply integral_congr_ae
  filter_upwards [hh] with x hx
  exact residual_gram_density_cancellation (f x) (g x) (h x) hx

/-- Scalar polar-coordinate cancellation. The r^2 factor is the Jacobian
for cylindrical coordinates; h/r^2 is the squared norm of du/u. -/
theorem cylindrical_density_cancellation (a h r : ℝ) (hr : r≠0) :
    (a/r^4)*h*r^2=a*(h/r^2) := by
  field_simp

/-- Rescaling a residual-area measure to probability would change the Gram
by the reciprocal of its mass; it is not a constant convention change when
that mass varies. This is an actual Bochner integral identity. -/
theorem density_rescale_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) (mass : ℝ) :
    (∫ x, (mass⁻¹:ℂ)*f x ∂μ)=(mass⁻¹:ℂ)*(∫ x, f x ∂μ) := by
  exact integral_const_mul _ _

end ArithCoh.Parshin.PrymArakelovSeparating
