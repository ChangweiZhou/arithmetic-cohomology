module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffHeatMass

/-! # Original native heat cutoff mass with fourth-power frequency suppression -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

def radialCutoffHeatConstant (φ : RadialTest) (t : ℝ) : ℝ :=
  (Real.exp (-1) / t) ^ 2 + 2 * ‖radialTestBoundedContinuous (testDeriv φ)‖ ^ 2 *
    (Real.exp (-1) / t + (1 / 2 : ℝ))

theorem radialCutoffHeatConstant_nonneg (φ : RadialTest) {t : ℝ} (ht : 0 < t) :
    0 ≤ radialCutoffHeatConstant φ t := by unfold radialCutoffHeatConstant; positivity

/-- Genuine original heat cutoff mass gains the SQUARE of the angular barrier,
hence fourth-power frequency decay. All domain/error estimates are produced. -/
theorem radialModeHeat_cutoff_mass_strong (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (hφ1 : ‖radialTestBoundedContinuous φ‖ ≤ 1) (R : ℝ)
    (hφR : ∀ r ∉ Icc (-R) R, φ r = 0)
    (hmode : 1 ≤ frequency n (1 / 2) ^ 2 / (2 * warp ℓ R ^ 2)) (u : RadialL2) :
    ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) (radialModeHeat ℓ hℓ n t u)‖ ^ 2 ≤
      (4 * radialCutoffHeatConstant φ t * ‖u‖ ^ 2) /
        (frequency n (1 / 2) ^ 2 / (2 * warp ℓ R ^ 2)) ^ 2 := by
  let a := frequency n (1 / 2) ^ 2 / (2 * warp ℓ R ^ 2)
  let c := a - 1 / 2
  let g := radialModeHeat ℓ hℓ n t u
  let gu : (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).domain :=
    ⟨g,radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩
  let X := ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) g‖
  let E := ‖radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ)) g‖ ^ 2
  have ha : 1 ≤ a := hmode
  have hc : 0 < c := by dsimp only [c]; linarith
  have hca : c ≤ a := by dsimp only [c]; linarith
  have hcoef : a ^ 2 ≤ 4 * c ^ 2 := by dsimp only [c]; nlinarith
  have hh := closedRadialLaplacian_cutoff_norm_sq_le ℓ (frequency n (1 / 2)) hℓ
    φ hφ hφ1 R hφR hc gu
  have hraw : X ^ 2 * c ^ 2 ≤ ‖closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ gu‖ ^ 2 +
      2 * c * E := (le_div_iff₀ (sq_pos_of_pos hc)).mp hh
  have hL := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    (radialModeHeat_laplacian_norm_le ℓ hℓ n ht u)
  have he := radialModeHeat_cutoff_derivative_error ℓ hℓ n ht φ R hφR u
  have he' : c * E ≤ ‖radialTestBoundedContinuous (testDeriv φ)‖ ^ 2 *
      (Real.exp (-1) / t + (1 / 2 : ℝ)) * ‖u‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hca (sq_nonneg
      ‖radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ)) g‖)
    exact hm.trans he
  have hbase : X ^ 2 * c ^ 2 ≤ radialCutoffHeatConstant φ t * ‖u‖ ^ 2 := by
    change ‖closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ gu‖ ^ 2 ≤
      ((Real.exp (-1) / t) * ‖u‖) ^ 2 at hL
    dsimp only [radialCutoffHeatConstant]
    nlinarith
  have hscale := mul_le_mul_of_nonneg_left hcoef (sq_nonneg X)
  apply (le_div_iff₀ (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one ha))).mpr
  change X ^ 2 * a ^ 2 ≤ _
  nlinarith

end ArithCoh.Jorgenson.Degeneration.Spin
