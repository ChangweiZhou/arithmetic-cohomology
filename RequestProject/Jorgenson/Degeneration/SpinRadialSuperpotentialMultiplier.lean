module
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestFactor
public import Mathlib.MeasureTheory.Function.Holder

/-! # The actual bounded connection multiplier on radial L²

Reuse mathlib's Hölder continuous bilinear multiplication rather than construct another
L² multiplier framework. The actual compact smooth multiplier is its restriction.
-/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem superpotential_abs_bound (ℓ k r : ℝ) : |superpotential ℓ k r| ≤ |k / ℓ| := by
  unfold superpotential warp
  rw [← div_div, abs_div, abs_of_pos (Real.cosh_pos r)]
  exact (div_le_iff₀ (Real.cosh_pos r)).mpr
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_cosh r) (abs_nonneg (k / ℓ)))

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
include hℓ

theorem superpotential_memLp_top :
    MemLp (fun r => (superpotential ℓ k r : ℂ)) ∞ (volume : Measure ℝ) := by
  apply memLp_top_of_bound
    ((Complex.continuous_ofReal.comp (superpotential_contDiff hℓ k).continuous).aestronglyMeasurable)
    |k / ℓ|
  apply Eventually.of_forall
  intro r
  simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using superpotential_abs_bound ℓ k r

def superpotentialLpTop : Lp ℂ ∞ (volume : Measure ℝ) :=
  (superpotential_memLp_top ℓ k hℓ).toLp _

def superpotentialMultiplier : RadialL2 →L[ℂ] RadialL2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure ℝ) ∞ 2 2 (superpotentialLpTop ℓ k hℓ)

theorem superpotentialMultiplier_ae (u : RadialL2) :
    (superpotentialMultiplier ℓ k hℓ u : ℝ → ℂ) =ᵐ[volume]
      fun r => (superpotential ℓ k r : ℂ) * u r := by
  have he := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (superpotentialLpTop ℓ k hℓ) u
  filter_upwards [he, (superpotential_memLp_top ℓ k hℓ).coeFn_toLp] with r h1 h2
  change (ContinuousLinearMap.mul ℂ ℂ).holder 2 (superpotentialLpTop ℓ k hℓ) u r = _
  rw [h1]
  change superpotentialLpTop ℓ k hℓ r * u r = _
  rw [show superpotentialLpTop ℓ k hℓ r = (superpotential ℓ k r : ℂ) from h2]

theorem superpotentialMultiplier_norm_le (u : RadialL2) :
    ‖superpotentialMultiplier ℓ k hℓ u‖ ≤ |k / ℓ| * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [superpotentialMultiplier_ae ℓ k hℓ u] with r hr
  rw [hr, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (superpotential_abs_bound ℓ k r) (norm_nonneg _)

theorem superpotentialMultiplier_onTest (f : RadialTest) :
    superpotentialMultiplier ℓ k hℓ (testL2 f) = testL2 (testMultiplier ℓ k hℓ f) := by
  apply Lp.ext
  filter_upwards [superpotentialMultiplier_ae ℓ k hℓ (testL2 f), coeFn_testL2 f,
    coeFn_testL2 (testMultiplier ℓ k hℓ f)] with r h1 h2 h3
  rw [h1, h2, h3, testMultiplier_apply]

theorem superpotentialMultiplier_symmetric (u v : RadialL2) :
    ⟪superpotentialMultiplier ℓ k hℓ u, v⟫_ℂ =
      ⟪u, superpotentialMultiplier ℓ k hℓ v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [superpotentialMultiplier_ae ℓ k hℓ u,
    superpotentialMultiplier_ae ℓ k hℓ v] with r hu hv
  rw [hu, hv]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
