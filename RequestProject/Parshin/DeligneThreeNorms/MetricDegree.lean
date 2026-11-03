import RequestProject.Parshin.DeligneThreeNorms.LineNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Sign of the metric correction under an actual line equivalence.
For Q oriented pairing -> determinant quotient, deg(pairing)=deg(quotient)
+log Q. A finite divisor alone cannot prove Q=1. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.DeligneThreeNorms
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma metric_log_ratio (e : E ≃ₗ[ℂ] ℂ) (φ : E ≃ₗ[ℂ] F)
    (x : E) (hx : x≠0) :
    Real.log (lineNormRatio e φ)=Real.log ‖φ x‖-Real.log ‖x‖ := by
  rw [← line_norm_ratio_section e φ x hx,Real.log_div]
  · exact norm_ne_zero_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr hx)
  · exact norm_ne_zero_iff.mpr hx

lemma degree_metric_transport (e : E ≃ₗ[ℂ] ℂ) (φ : E ≃ₗ[ℂ] F)
    (x : E) (hx : x≠0) (finite degE degF : ℝ)
    (hE : degE=finite-Real.log ‖x‖)
    (hF : degF=finite-Real.log ‖φ x‖) :
    degE=degF+Real.log (lineNormRatio e φ) := by
  rw [metric_log_ratio e φ x hx]
  linarith

/-- A positive scalar at a complex place realizes any real logarithmic
norm. This does not construct a rescaled global Hermitian metric. -/
lemma scalar_metric_anomaly (a : ℝ) : Real.log ‖(Real.exp a : ℂ)‖=a := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.log_exp]
end ArithCoh.Parshin.DeligneThreeNorms
