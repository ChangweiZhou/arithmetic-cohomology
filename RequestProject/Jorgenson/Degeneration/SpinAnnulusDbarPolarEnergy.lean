module
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusDbarRadialEnergy

/-! Genuine polar integration of the original annulus dbar model form energy. -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Plumbing Cylinder ArithCoh.Archimedean
/-- Polar-coordinate integration of the literal SAME original model spin mass. -/
theorem annulusModeTest_dbar_model_integral (τ : Parameter) (n : ℤ)
    (v : 𝓓(annulusLogStrip τ,ℂ)) :
    (∫ z : ℂ, neckFrameMetric τ z * Complex.normSq (localDbar (annulusModeTest τ n v) z)) =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ),
        ‖deriv (v : ℝ → ℂ) (Real.log r) - (((n : ℝ)+1/2 : ℝ) : ℂ) * v (Real.log r)‖ ^ 2 / (4 * Collar.lam (Real.pi / τ.logLength) (Real.log r) * r) := by
  rw [← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  have hh :
      (∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • (neckFrameMetric τ (Complex.polarCoord.symm p) *
          Complex.normSq (localDbar (annulusModeTest τ n v) (Complex.polarCoord.symm p)))) =
      ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (‖deriv (v : ℝ → ℂ) (Real.log p.1) - (((n : ℝ)+1/2 : ℝ) : ℂ) * v (Real.log p.1)‖ ^ 2 / (4 * Collar.lam (Real.pi / τ.logLength) (Real.log p.1) * p.1)) * (1 : ℝ) := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    dsimp only
    have hr : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm,abs_of_pos hr]
    rw [annulusModeTest_dbar_model_density τ n v (norm_ne_zero_iff.mp (hn ▸ hr.ne')),hn,smul_eq_mul]
    field_simp
  rw [hh,Measure.volume_eq_prod, setIntegral_prod_mul
    (fun r : ℝ => ‖deriv (v : ℝ → ℂ) (Real.log r) - (((n : ℝ)+1/2 : ℝ) : ℂ) * v (Real.log r)‖ ^ 2 / (4 * Collar.lam (Real.pi / τ.logLength) (Real.log r) * r))
    (fun _ : ℝ => (1 : ℝ))]
  simp only [integral_const,measureReal_restrict_apply MeasurableSet.univ,univ_inter,
    Real.volume_real_Ioo_of_le (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_nonneg]),
    smul_eq_mul,mul_one]
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
