module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCanonicalKernel

/-! # The canonical radial kernel acts as the SAME original heat at every point -/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {t : ℝ} (ht : 0 < t)

theorem radialModeHeatPointRiesz_half (x : ℝ) :
    radialModeHeatPointRiesz ℓ hℓ n ht x =
      radialModeHeat ℓ hℓ n (t / 2) (radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) x) := by
  simpa only [add_halves] using radialModeHeatPointRiesz_add ℓ hℓ n (half_pos ht) (half_pos ht) x

theorem spinRadialCanonicalKernel_row_ae (x : ℝ) :
    spinRadialCanonicalKernel ℓ hℓ n ht x =ᵐ[volume]
      fun y => star (radialModeHeatPointRiesz ℓ hℓ n ht x y) := by
  filter_upwards [radialModeHeatBounded_ae ℓ hℓ n (half_pos ht)
    (radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) x)] with y hy
  rw [spinRadialCanonicalKernel_row_formula,hy,radialModeHeatPointRiesz_half ℓ hℓ n ht x]

theorem spinRadialCanonicalKernel_row_memLp (x : ℝ) :
    MemLp (spinRadialCanonicalKernel ℓ hℓ n ht x) 2 (volume : Measure ℝ) := by
  exact (memLp_congr_ae (spinRadialCanonicalKernel_row_ae ℓ hℓ n ht x)).mpr
    (Lp.memLp (radialModeHeatPointRiesz ℓ hℓ n ht x)).star

theorem spinRadialCanonicalKernel_mul_integrable (x : ℝ) (u : RadialL2) :
    Integrable (fun y => spinRadialCanonicalKernel ℓ hℓ n ht x y * u y) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (radialModeHeatPointRiesz ℓ hℓ n ht x) u).congr
  filter_upwards [spinRadialCanonicalKernel_row_ae ℓ hℓ n ht x] with y hy
  rw [hy]
  simp only [RCLike.inner_apply,starRingEnd_apply]
  ring

/-- A literal absolutely integrable kernel formula for EVERY original L2 input
at EVERY receiving point, for the produced continuous native heat representative. -/
theorem radialModeHeatBounded_canonical_kernel (u : RadialL2) (x : ℝ) :
    radialModeHeatBounded ℓ hℓ n ht u x =
      ∫ y, spinRadialCanonicalKernel ℓ hℓ n ht x y * u y := by
  rw [← radialModeHeatPointRiesz_inner,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spinRadialCanonicalKernel_row_ae ℓ hℓ n ht x] with y hy
  rw [hy]
  simp only [RCLike.inner_apply,starRingEnd_apply]
  ring

theorem radialModeHeat_canonical_kernel (u : RadialL2) :
    (radialModeHeat ℓ hℓ n t u : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y, spinRadialCanonicalKernel ℓ hℓ n ht x y * u y := by
  exact (radialModeHeatBounded_ae ℓ hℓ n ht u).symm.trans
    (Eventually.of_forall (radialModeHeatBounded_canonical_kernel ℓ hℓ n ht u))

/-- Exact mass-square of every kernel row from its actual Riesz vector. -/
theorem spinRadialCanonicalKernel_row_square (x : ℝ) :
    (∫ y, ‖spinRadialCanonicalKernel ℓ hℓ n ht x y‖ ^ 2) =
      ‖radialModeHeatPointRiesz ℓ hℓ n ht x‖ ^ 2 := by
  rw [ArithCoh.Archimedean.complexL2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [spinRadialCanonicalKernel_row_ae ℓ hℓ n ht x] with y hy
  rw [hy,norm_star]

theorem spinRadialCanonicalKernel_row_square_uniform (x : ℝ) :
    (∫ y, ‖spinRadialCanonicalKernel ℓ hℓ n ht x y‖ ^ 2) ≤
      6 + 4 * (Real.exp (-1) / t) := by
  rw [spinRadialCanonicalKernel_row_square]
  exact radialModeHeatPointRiesz_norm_sq ℓ hℓ n ht x

end ArithCoh.Jorgenson.Degeneration.Spin
