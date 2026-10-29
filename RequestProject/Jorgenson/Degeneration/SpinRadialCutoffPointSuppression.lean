module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffPointEnergy
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffHeatSuppression

/-! # Summable high-mode point evaluation from original native cutoff energy -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

/-- Quantitative actual native heat point bound before scalar absorption. -/
theorem radialModeHeat_cutoff_point_action (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (hφ1 : ‖radialTestBoundedContinuous φ‖ ≤ 1) (u : RadialL2) (x : ℝ) (hx : φ x = 1) :
    ‖radialModeHeatBounded ℓ hℓ n ht u x‖ ^ 2 ≤
      4 * ((3 / 2 : ℝ) *
        ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) (radialModeHeat ℓ hℓ n t u)‖ ^ 2 +
        (Real.exp (-1) / t) * ‖u‖ *
          ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) (radialModeHeat ℓ hℓ n t u)‖ +
        ‖radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
          (radialModeHeat ℓ hℓ n t u)‖ ^ 2) := by
  let k := frequency n (1 / 2)
  let g := radialModeHeat ℓ hℓ n t u
  let gu : (closedRadialLaplacian ℓ k hℓ).domain :=
    ⟨g,radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩
  let Φ := radialBoundedMultiplier (radialTestBoundedContinuous φ)
  let Ψ := radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
  obtain ⟨hd,hp⟩ := radialModeHeat_cutoff_point_form ℓ hℓ n ht φ hφ u x hx
  obtain ⟨hd',he⟩ := closedRadialLaplacian_cutoff_energy ℓ k hℓ φ hφ gu
  rw [he] at hp
  have hΦ := (radialBoundedMultiplier_norm (radialTestBoundedContinuous φ) (Φ g)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hφ1 (norm_nonneg (Φ g)))
  have hi := (Complex.re_le_norm (inner ℂ (closedRadialLaplacian ℓ k hℓ gu) (Φ (Φ g)))).trans
    (norm_inner_le_norm _ _)
  have hm := mul_le_mul (radialModeHeat_laplacian_norm_le ℓ hℓ n ht u) hΦ
    (norm_nonneg _) (by positivity : 0 ≤ (Real.exp (-1) / t) * ‖u‖)
  change ‖radialModeHeatBounded ℓ hℓ n ht u x‖ ^ 2 ≤
    4 * ((3 / 2 : ℝ) * ‖Φ g‖ ^ 2 + (Real.exp (-1) / t) * ‖u‖ * ‖Φ g‖ + ‖Ψ g‖ ^ 2)
  nlinarith

def radialCutoffPointConstant (φ : RadialTest) (t : ℝ) : ℝ :=
  4 * (6 * radialCutoffHeatConstant φ t +
    2 * (Real.exp (-1) / t) * (radialCutoffHeatConstant φ t + 1) +
    ‖radialTestBoundedContinuous (testDeriv φ)‖ ^ 2 * (Real.exp (-1) / t + (1 / 2 : ℝ)))

theorem radialCutoffPointConstant_nonneg (φ : RadialTest) {t : ℝ} (ht : 0 < t) :
    0 ≤ radialCutoffPointConstant φ t := by
  have hh := radialCutoffHeatConstant_nonneg φ ht
  unfold radialCutoffPointConstant
  positivity

/-- The actual original heat point functional gains INVERSE SQUARE angular
frequency, sufficient for a summable canonical kernel majorant once a concrete
cutoff and the finite exceptional-mode threshold are attached. -/
theorem radialModeHeat_cutoff_point_strong (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (hφ1 : ‖radialTestBoundedContinuous φ‖ ≤ 1) (R : ℝ)
    (hφR : ∀ r ∉ Icc (-R) R, φ r = 0)
    (hmode : 1 ≤ frequency n (1 / 2) ^ 2 / (2 * warp ℓ R ^ 2))
    (u : RadialL2) (x : ℝ) (hx : φ x = 1) :
    ‖radialModeHeatBounded ℓ hℓ n ht u x‖ ^ 2 ≤
      (radialCutoffPointConstant φ t * ‖u‖ ^ 2) /
        (frequency n (1 / 2) ^ 2 / (2 * warp ℓ R ^ 2)) := by
  let a := frequency n (1 / 2) ^ 2 / (2 * warp ℓ R ^ 2)
  let C := radialCutoffHeatConstant φ t
  let g := radialModeHeat ℓ hℓ n t u
  let X := ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) g‖
  let E := ‖radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ)) g‖ ^ 2
  have ha : 1 ≤ a := hmode
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hC : 0 ≤ C := radialCutoffHeatConstant_nonneg φ ht
  have hm := radialModeHeat_cutoff_mass_strong ℓ hℓ n ht φ hφ hφ1 R hφR hmode u
  have hmass : X ^ 2 * a ^ 2 ≤ 4 * C * ‖u‖ ^ 2 := (le_div_iff₀ (sq_pos_of_pos ha0)).mp hm
  have hX : 0 ≤ X := norm_nonneg _
  have hnorm : a * X ≤ 2 * (C + 1) * ‖u‖ := by
    apply (sq_le_sq₀ (mul_nonneg ha0.le hX) (by positivity)).mp
    have hCsq : C ≤ (C + 1) ^ 2 := by nlinarith [sq_nonneg C]
    have hscale := mul_le_mul_of_nonneg_right hCsq (sq_nonneg ‖u‖)
    nlinarith
  have hmass' : a * X ^ 2 ≤ 4 * C * ‖u‖ ^ 2 := by
    have haa : a ≤ a ^ 2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right haa (sq_nonneg X)
    nlinarith
  have he := radialModeHeat_cutoff_derivative_error ℓ hℓ n ht φ R hφR u
  have hp := radialModeHeat_cutoff_point_action ℓ hℓ n ht φ hφ hφ1 u x hx
  have hp' := mul_le_mul_of_nonneg_left hp ha0.le
  have hcross := mul_le_mul_of_nonneg_left hnorm
    (by positivity : 0 ≤ (Real.exp (-1) / t) * ‖u‖)
  apply (le_div_iff₀ ha0).mpr
  dsimp only [radialCutoffPointConstant]
  change ‖radialModeHeatBounded ℓ hℓ n ht u x‖ ^ 2 * a ≤ _
  change a * E ≤ _ at he
  nlinarith

end ArithCoh.Jorgenson.Degeneration.Spin
