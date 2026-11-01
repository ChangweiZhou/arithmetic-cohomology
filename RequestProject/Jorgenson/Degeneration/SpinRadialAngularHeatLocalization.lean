module
public import RequestProject.Jorgenson.Degeneration.SpinRadialAngularMass

/-! # Native original spin heat: actual high-mode localization on Fermi windows -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem radialAngularWeight_window (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    (R r : ℝ) (hr : |r| ≤ R) :
    k ^ 2 / (2 * warp ℓ R ^ 2) ≤ radialAngularWeight ℓ k r := by
  have hc : Real.cosh r ≤ Real.cosh R := Real.cosh_le_cosh.mpr (hr.trans (le_abs_self R))
  have hw : warp ℓ r ^ 2 ≤ warp ℓ R ^ 2 := by
    unfold warp
    rw [mul_pow,mul_pow]
    gcongr
  have hd : 0 < 2 * warp ℓ r ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hℓ (Real.cosh_pos r).ne'))
  exact div_le_div₀ (sq_nonneg _) (le_refl _) hd
    (mul_le_mul_of_nonneg_left hw (by norm_num))

theorem radialAngularMass_window (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (R : ℝ) (u : RadialL2) :
    (k ^ 2 / (2 * warp ℓ R ^ 2)) * (∫ r in Icc (-R) R, ‖u r‖ ^ 2) ≤
      ∫ r, radialAngularWeight ℓ k r * ‖u r‖ ^ 2 := by
  have hs : Integrable (fun r => ‖u r‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hw := radialAngularMass_integrable ℓ k hℓ u
  calc
    _ = ∫ r in Icc (-R) R, (k ^ 2 / (2 * warp ℓ R ^ 2)) * ‖u r‖ ^ 2 :=
      (integral_const_mul _ _).symm
    _ ≤ ∫ r in Icc (-R) R, radialAngularWeight ℓ k r * ‖u r‖ ^ 2 := by
      apply setIntegral_mono_on ((hs.const_mul _).integrableOn) hw.integrableOn measurableSet_Icc
      intro r hr
      exact mul_le_mul_of_nonneg_right
        (radialAngularWeight_window ℓ k hℓ R r (abs_le.mpr hr)) (sq_nonneg _)
    _ ≤ _ := setIntegral_le_integral hw (Eventually.of_forall fun r =>
      mul_nonneg (radialAngularWeight_nonneg ℓ k r) (sq_nonneg _))

theorem radialModeHeat_angular_mass (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    (∫ r, radialAngularWeight ℓ (frequency n (1 / 2)) r *
      ‖radialModeHeat ℓ hℓ n t u r‖ ^ 2) ≤
      (Real.exp (-1) / t + (1 / 2 : ℝ)) * ‖u‖ ^ 2 := by
  have hb := radialAngularMass_le_spin_energy ℓ (frequency n (1 / 2)) hℓ
    ⟨radialModeHeat ℓ hℓ n t u,radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩
  have hs := radialModeHeat_energy_le ℓ hℓ n ht u
  have hn := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (radialModeHeat_contracts ℓ hℓ n ht u)
  nlinarith

/-- Native heat output is suppressed in a fixed radial window by the SQUARE
of the actual half-mode frequency. No compact Dirichlet replacement is used. -/
theorem radialModeHeat_window_mass_decay (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (R : ℝ) (u : RadialL2) :
    (∫ r in Icc (-R) R, ‖radialModeHeat ℓ hℓ n t u r‖ ^ 2) ≤
      ((Real.exp (-1) / t + (1 / 2 : ℝ)) * ‖u‖ ^ 2) /
        (frequency n (1 / 2) ^ 2 / (2 * warp ℓ R ^ 2)) := by
  have hf : 0 < frequency n (1 / 2) ^ 2 :=
    (sq_pos_of_pos Real.pi_pos).trans_le (half_frequency_sq n)
  have hc : 0 < frequency n (1 / 2) ^ 2 / (2 * warp ℓ R ^ 2) :=
    div_pos hf (mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hℓ (Real.cosh_pos R).ne')))
  apply (le_div_iff₀ hc).mpr
  have hh := (radialAngularMass_window ℓ (frequency n (1 / 2)) hℓ R
    (radialModeHeat ℓ hℓ n t u)).trans (radialModeHeat_angular_mass ℓ hℓ n ht u)
  simpa only [mul_comm] using hh

end ArithCoh.Jorgenson.Degeneration.Spin
