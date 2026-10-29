module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCanonicalKernelAction

/-! # Actual all-point radial heat kernel convolution and trace density -/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)

theorem spinRadialCanonicalKernel_split {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    spinRadialCanonicalKernel ℓ hℓ n (add_pos hs ht) x y =
      inner ℂ (radialModeHeatPointRiesz ℓ hℓ n hs x)
        (radialModeHeatPointRiesz ℓ hℓ n ht y) := by
  have h1 := spinRadialCanonicalKernel_row_ae ℓ hℓ n (add_pos hs ht) x
  have h2 := radialModeHeatBounded_ae ℓ hℓ n ht (radialModeHeatPointRiesz ℓ hℓ n hs x)
  have hae : spinRadialCanonicalKernel ℓ hℓ n (add_pos hs ht) x =ᵐ[volume]
      fun z => star (radialModeHeatBounded ℓ hℓ n ht
        (radialModeHeatPointRiesz ℓ hℓ n hs x) z) := by
    filter_upwards [h1,h2] with z hz1 hz2
    rw [hz1,radialModeHeatPointRiesz_add ℓ hℓ n hs ht x,← hz2]
  have he := ((spinRadialCanonicalKernel_row_continuous ℓ hℓ n (add_pos hs ht) x).ae_eq_iff_eq volume
    (radialModeHeatBounded ℓ hℓ n ht (radialModeHeatPointRiesz ℓ hℓ n hs x)).continuous.star).mp hae
  rw [congrFun he y,← radialModeHeatPointRiesz_inner]
  exact inner_conj_symm _ _

theorem spinRadialCanonicalKernel_convolution_integrable {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    Integrable (fun z => spinRadialCanonicalKernel ℓ hℓ n hs x z *
      spinRadialCanonicalKernel ℓ hℓ n ht z y) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (radialModeHeatPointRiesz ℓ hℓ n hs x)
    (radialModeHeatPointRiesz ℓ hℓ n ht y)).congr
  filter_upwards [spinRadialCanonicalKernel_row_ae ℓ hℓ n hs x,
    spinRadialCanonicalKernel_row_ae ℓ hℓ n ht y] with z hz1 hz2
  rw [← spinRadialCanonicalKernel_hermitian ℓ hℓ n ht z y,hz1,hz2,star_star]
  simp only [RCLike.inner_apply,starRingEnd_apply]
  ring

/-- The SAME original kernel satisfies literal absolutely integrable spatial
convolution at EVERY pair of receiving/source points. -/
theorem spinRadialCanonicalKernel_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    spinRadialCanonicalKernel ℓ hℓ n (add_pos hs ht) x y =
      ∫ z, spinRadialCanonicalKernel ℓ hℓ n hs x z *
        spinRadialCanonicalKernel ℓ hℓ n ht z y := by
  rw [spinRadialCanonicalKernel_split ℓ hℓ n hs ht x y,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spinRadialCanonicalKernel_row_ae ℓ hℓ n hs x,
    spinRadialCanonicalKernel_row_ae ℓ hℓ n ht y] with z hz1 hz2
  rw [← spinRadialCanonicalKernel_hermitian ℓ hℓ n ht z y,hz1,hz2,star_star]
  simp only [RCLike.inner_apply,starRingEnd_apply]
  ring

/-- The literal original diagonal is the produced Parseval heat trace density. -/
theorem spinRadialCanonicalKernel_diagonal_hasSum {t : ℝ} (ht : 0 < t)
    {ι : Type*} (b : HilbertBasis ι ℂ RadialL2) (x : ℝ) :
    HasSum (fun i => ‖radialModeHeatBounded ℓ hℓ n (half_pos ht) (b i) x‖ ^ 2)
      (spinRadialCanonicalKernel ℓ hℓ n ht x x).re := by
  rw [spinRadialCanonicalKernel_diagonal,Complex.ofReal_re]
  exact radialModeHeatBounded_point_hasSum ℓ hℓ n (half_pos ht) b x

end ArithCoh.Jorgenson.Degeneration.Spin
