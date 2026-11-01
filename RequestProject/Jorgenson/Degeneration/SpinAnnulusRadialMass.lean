module
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusTests
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! The actual single-valued annulus modes have a radial model mass density.
Polar substitution retains the genuine angular period 2π. -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Plumbing Cylinder

theorem annulusModeTest_norm_square (τ : Parameter) (n : ℤ)
    (v : 𝓓(annulusLogStrip τ,ℂ)) {z : ℂ} (hz : z ≠ 0) :
    ‖annulusModeTest τ n v z‖ ^ 2 * ‖z‖ = ‖v (Real.log ‖z‖)‖ ^ 2 := by
  have h := congrArg (fun c : ℂ => ‖c‖ ^ 2)
    (annulusModeTest_logPullback τ n v (Complex.log z))
  simpa only [logCoefficient,norm_mul,mul_pow,logHalfFrame_norm_square,
    Complex.exp_log hz,complexModeCoefficient,angularMode_norm,mul_one,Complex.log_re] using h

theorem annulusModeTest_model_density (τ : Parameter) (n : ℤ)
    (v : 𝓓(annulusLogStrip τ,ℂ)) {z : ℂ} (hz : z ≠ 0) :
    neckModelDensity τ z * (neckFrameMetric τ z * Complex.normSq (annulusModeTest τ n v z)) =
      Collar.lam (Real.pi / τ.logLength) (Real.log ‖z‖) / ‖z‖ ^ 2 *
        ‖v (Real.log ‖z‖)‖ ^ 2 := by
  have hn := annulusModeTest_norm_square τ n v hz
  rw [Complex.normSq_eq_norm_sq]
  unfold neckModelDensity modelDensity neckFrameMetric logFrameMetric
  by_cases hl : Collar.lam (Real.pi / τ.logLength) (Real.log ‖z‖) = 0
  · simp [hl]
  · have h0 := norm_ne_zero_iff.mpr hz
    field_simp
    nlinarith [hn]

/-- Polar-coordinate integration of the literal SAME original model spin mass. -/
theorem annulusModeTest_model_integral (τ : Parameter) (n : ℤ)
    (v : 𝓓(annulusLogStrip τ,ℂ)) :
    (∫ z : ℂ, neckModelDensity τ z * (neckFrameMetric τ z * Complex.normSq (annulusModeTest τ n v z))) =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ),
        Collar.lam (Real.pi / τ.logLength) (Real.log r) / r * ‖v (Real.log r)‖ ^ 2 := by
  rw [← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  have hh :
      (∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • (neckModelDensity τ (Complex.polarCoord.symm p) *
          (neckFrameMetric τ (Complex.polarCoord.symm p) *
            Complex.normSq (annulusModeTest τ n v (Complex.polarCoord.symm p))))) =
      ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (Collar.lam (Real.pi / τ.logLength) (Real.log p.1) / p.1 * ‖v (Real.log p.1)‖ ^ 2) * (1 : ℝ) := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    dsimp only
    have hr : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm,abs_of_pos hr]
    rw [annulusModeTest_model_density τ n v (norm_ne_zero_iff.mp (hn ▸ hr.ne')),hn,smul_eq_mul]
    field_simp
  rw [hh,Measure.volume_eq_prod, setIntegral_prod_mul
    (fun r : ℝ => Collar.lam (Real.pi / τ.logLength) (Real.log r) / r * ‖v (Real.log r)‖ ^ 2)
    (fun _ : ℝ => (1 : ℝ))]
  simp only [integral_const,measureReal_restrict_apply MeasurableSet.univ,univ_inter,
    Real.volume_real_Ioo_of_le (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_nonneg]),
    smul_eq_mul,mul_one]
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
