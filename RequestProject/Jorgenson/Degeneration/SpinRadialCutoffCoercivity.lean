module
public import RequestProject.Jorgenson.Degeneration.SpinRadialAngularFormLocalization
public import RequestProject.Jorgenson.Degeneration.SpinRadialAngularHeatLocalization
public import RequestProject.Jorgenson.Degeneration.SpinRadialMultiplierLocalization

/-! # Original cutoff coercivity and quadratic Caccioppoli absorption -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

/-- Elementary absorption with its positive denominator explicit. -/
theorem radialQuadratic_absorption {a x F E : ℝ} (ha : 0 < a)
    (h : a * x ^ 2 ≤ F * x + E) :
    x ^ 2 ≤ (F ^ 2 + 2 * a * E) / a ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  have hh := mul_le_mul_of_nonneg_left h ha.le
  nlinarith [sq_nonneg (a * x - F)]

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (φ : RadialTest)
  (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
  (hφ1 : ‖radialTestBoundedContinuous φ‖ ≤ 1) (R : ℝ)
  (hφR : ∀ r ∉ Icc (-R) R, φ r = 0)

/- The cutoff vector remains on the SAME original form domain, and its actual
window barrier controls its norm with the literal cutoff derivative error. -/
include hφ hφ1 hφR in
theorem closedRadialLaplacian_cutoff_coercivity
    (u : (closedRadialLaplacian ℓ k hℓ).domain) :
    (k ^ 2 / (2 * warp ℓ R ^ 2) - 1 / 2) *
      ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2)‖ ^ 2 ≤
      ‖closedRadialLaplacian ℓ k hℓ u‖ *
        ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2)‖ +
      ‖radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ)) (u : RadialL2)‖ ^ 2 := by
  have hr := radialBoundedMultiplier_output_norm_sq_on_support
    (radialTestBoundedContinuous φ) measurableSet_Icc hφR (u : RadialL2)
  have hb := radialAngularMass_window ℓ k hℓ R
    (radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2))
  rw [← hr] at hb
  have hc := closedRadialLaplacian_cutoff_angular_mass_norm ℓ k hℓ φ hφ hφ1 u
  nlinarith

/- Actual high-mode cutoff mass gains TWO powers of the positive angular gap,
with no supplied unbounded-domain or heat-localization premise. -/
include hφ hφ1 hφR in
theorem closedRadialLaplacian_cutoff_norm_sq_le
    (hgap : 0 < k ^ 2 / (2 * warp ℓ R ^ 2) - 1 / 2)
    (u : (closedRadialLaplacian ℓ k hℓ).domain) :
    ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) (u : RadialL2)‖ ^ 2 ≤
      (‖closedRadialLaplacian ℓ k hℓ u‖ ^ 2 +
        2 * (k ^ 2 / (2 * warp ℓ R ^ 2) - 1 / 2) *
          ‖radialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ)) (u : RadialL2)‖ ^ 2) /
        (k ^ 2 / (2 * warp ℓ R ^ 2) - 1 / 2) ^ 2 :=
  radialQuadratic_absorption hgap
    (closedRadialLaplacian_cutoff_coercivity ℓ k hℓ φ hφ hφ1 R hφR u)

end ArithCoh.Jorgenson.Degeneration.Spin
