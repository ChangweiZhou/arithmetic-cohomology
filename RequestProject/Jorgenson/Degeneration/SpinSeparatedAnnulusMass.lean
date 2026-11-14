module
public import RequestProject.Jorgenson.Degeneration.SpinRadialLogProfileMass
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusRadialMass
@[expose] public noncomputable section
open Set MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Plumbing Cylinder
theorem separatedAnnulus_model_density (τ : Parameter) (g : ℂ → ℂ) (v : ℝ → ℂ)
    (hnorm : ∀ z : ℂ, z ≠ 0 → ‖g z‖ ^ 2 * ‖z‖ = ‖v (Real.log ‖z‖)‖ ^ 2) {z : ℂ} (hz : z ≠ 0) :
    neckModelDensity τ z * (neckFrameMetric τ z * Complex.normSq (g z)) =
      Collar.lam (Real.pi / τ.logLength) (Real.log ‖z‖) / ‖z‖ ^ 2 *
        ‖v (Real.log ‖z‖)‖ ^ 2 := by
  have hn := hnorm z hz
  rw [Complex.normSq_eq_norm_sq]
  unfold neckModelDensity modelDensity neckFrameMetric logFrameMetric
  by_cases hl : Collar.lam (Real.pi / τ.logLength) (Real.log ‖z‖) = 0
  · simp [hl]
  · have h0 := norm_ne_zero_iff.mpr hz
    field_simp
    nlinarith [hn]

/-- Polar-coordinate integration of the literal SAME original model spin mass. -/
theorem separatedAnnulus_model_integral (τ : Parameter) (g : ℂ → ℂ) (v : ℝ → ℂ)
    (hnorm : ∀ z : ℂ, z ≠ 0 → ‖g z‖ ^ 2 * ‖z‖ = ‖v (Real.log ‖z‖)‖ ^ 2) :
    (∫ z : ℂ, neckModelDensity τ z * (neckFrameMetric τ z * Complex.normSq (g z))) =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ),
        Collar.lam (Real.pi / τ.logLength) (Real.log r) / r * ‖v (Real.log r)‖ ^ 2 := by
  rw [← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  have hh :
      (∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • (neckModelDensity τ (Complex.polarCoord.symm p) *
          (neckFrameMetric τ (Complex.polarCoord.symm p) *
            Complex.normSq (g (Complex.polarCoord.symm p))))) =
      ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        (Collar.lam (Real.pi / τ.logLength) (Real.log p.1) / p.1 * ‖v (Real.log p.1)‖ ^ 2) * (1 : ℝ) := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    dsimp only
    have hr : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm,abs_of_pos hr]
    rw [separatedAnnulus_model_density τ g v hnorm (norm_ne_zero_iff.mp (hn ▸ hr.ne')),hn,smul_eq_mul]
    field_simp
  rw [hh,Measure.volume_eq_prod, setIntegral_prod_mul
    (fun r : ℝ => Collar.lam (Real.pi / τ.logLength) (Real.log r) / r * ‖v (Real.log r)‖ ^ 2)
    (fun _ : ℝ => (1 : ℝ))]
  simp only [integral_const,measureReal_restrict_apply MeasurableSet.univ,univ_inter,
    Real.volume_real_Ioo_of_le (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_nonneg]),
    smul_eq_mul,mul_one]
  ring

theorem separatedAnnulus_radial_integral (τ : Parameter) (g : ℂ → ℂ) (f : ℝ → ℂ)
    (hnorm : ∀ z : ℂ, z ≠ 0 → ‖g z‖ ^ 2 * ‖z‖ =
      ‖radialLogProfile τ f (Real.log ‖z‖)‖ ^ 2) :
    (∫ z : ℂ, neckModelDensity τ z * (neckFrameMetric τ z * Complex.normSq (g z))) =
      2 * Real.pi * ∫ r, ‖f r‖ ^ 2 := by
  rw [separatedAnnulus_model_integral τ g (radialLogProfile τ f) hnorm,
    complexLogRadiusMass_integral, radialLogProfile_mass]
end ArithCoh.Jorgenson.Degeneration.Spin

