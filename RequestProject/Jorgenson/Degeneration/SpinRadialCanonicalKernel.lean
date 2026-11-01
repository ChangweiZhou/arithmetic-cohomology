module
public import RequestProject.Jorgenson.Degeneration.SpinRadialHeatSymmetry
public import RequestProject.Jorgenson.Degeneration.SpinRadialUniformPointSquareSum

/-! # Canonical original spin radial kernel from actual heat evaluation vectors

The original semigroup and Riesz representation produce a pointwise kernel,
Hermitian symmetry, a nonnegative diagonal and uniform (coarse) sup bounds.
No sharp off-diagonal Gaussian estimate or full angular sum is asserted.
-/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)

theorem radialModeHeatPointRiesz_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    radialModeHeatPointRiesz ℓ hℓ n (add_pos hs ht) x =
      radialModeHeat ℓ hℓ n t (radialModeHeatPointRiesz ℓ hℓ n hs x) := by
  apply ext_inner_right ℂ
  intro u
  rw [radialModeHeat_inner,radialModeHeatPointRiesz_inner,radialModeHeatPointRiesz_inner,
    radialModeHeatBounded_add ℓ hℓ n hs ht]

def spinRadialCanonicalKernel {t : ℝ} (ht : 0 < t) (x y : ℝ) : ℂ :=
  inner ℂ (radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) x)
    (radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) y)

theorem spinRadialCanonicalKernel_hermitian {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    star (spinRadialCanonicalKernel ℓ hℓ n ht y x) =
      spinRadialCanonicalKernel ℓ hℓ n ht x y := inner_conj_symm _ _

theorem spinRadialCanonicalKernel_diagonal {t : ℝ} (ht : 0 < t) (x : ℝ) :
    spinRadialCanonicalKernel ℓ hℓ n ht x x =
      ((‖radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) x‖ ^ 2 : ℝ) : ℂ) := by
  simpa only [Complex.ofReal_pow] using
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) x)

theorem spinRadialCanonicalKernel_diagonal_nonneg {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ (spinRadialCanonicalKernel ℓ hℓ n ht x x).re := by
  rw [spinRadialCanonicalKernel_diagonal,Complex.ofReal_re]
  exact sq_nonneg _

theorem spinRadialCanonicalKernel_sup {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖spinRadialCanonicalKernel ℓ hℓ n ht x y‖ ≤ 6 + 8 * (Real.exp (-1) / t) := by
  have hx := radialModeHeatPointRiesz_norm_sq ℓ hℓ n (half_pos ht) x
  have hy := radialModeHeatPointRiesz_norm_sq ℓ hℓ n (half_pos ht) y
  have hh := norm_inner_le_norm (𝕜 := ℂ) (radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) x)
    (radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) y)
  have he : 6 + 4 * (Real.exp (-1) / (t / 2)) = 6 + 8 * (Real.exp (-1) / t) := by ring
  rw [he] at hx hy
  change ‖inner ℂ _ _‖ ≤ _
  nlinarith [sq_nonneg (‖radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) x‖ -
    ‖radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) y‖)]

theorem spinRadialCanonicalKernel_row_formula {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    spinRadialCanonicalKernel ℓ hℓ n ht x y =
      star (radialModeHeatBounded ℓ hℓ n (half_pos ht)
        (radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) x) y) := by
  rw [← radialModeHeatPointRiesz_inner]
  exact (inner_conj_symm _ _).symm

theorem spinRadialCanonicalKernel_row_continuous {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Continuous (fun y => spinRadialCanonicalKernel ℓ hℓ n ht x y) := by
  have he : (fun y => spinRadialCanonicalKernel ℓ hℓ n ht x y) =
      fun y => star (radialModeHeatBounded ℓ hℓ n (half_pos ht)
        (radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) x) y) :=
    funext (spinRadialCanonicalKernel_row_formula ℓ hℓ n ht x)
  rw [he]
  exact (radialModeHeatBounded ℓ hℓ n (half_pos ht)
    (radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) x)).continuous.star

theorem spinRadialCanonicalKernel_column_continuous {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Continuous (fun x => spinRadialCanonicalKernel ℓ hℓ n ht x y) := by
  have he : (fun x => spinRadialCanonicalKernel ℓ hℓ n ht x y) =
      fun x => star (spinRadialCanonicalKernel ℓ hℓ n ht y x) :=
    funext (fun x => (spinRadialCanonicalKernel_hermitian ℓ hℓ n ht x y).symm)
  rw [he]
  exact (spinRadialCanonicalKernel_row_continuous ℓ hℓ n ht y).star

theorem spinRadialCanonicalKernel_measurable {t : ℝ} (ht : 0 < t) :
    Measurable (Function.uncurry (spinRadialCanonicalKernel ℓ hℓ n ht)) :=
  measurable_uncurry_of_continuous_of_measurable
    (spinRadialCanonicalKernel_column_continuous ℓ hℓ n ht)
    (fun x => (spinRadialCanonicalKernel_row_continuous ℓ hℓ n ht x).measurable)

end ArithCoh.Jorgenson.Degeneration.Spin
