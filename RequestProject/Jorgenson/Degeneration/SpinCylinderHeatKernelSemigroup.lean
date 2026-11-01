module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatKernelAction
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatKernelMeasurability
public import RequestProject.Jorgenson.Degeneration.SpinRadialCanonicalKernelSemigroup

/-! # Literal full original cylinder heat kernel convolution at every point -/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0)

theorem cylinderHeatKernelSeries_split {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (p q : CylinderCoordinates) :
    cylinderHeatKernelSeries ℓ hℓ (add_pos hs ht) p q =
      inner ℂ (cylinderHeatPointRiesz ℓ hℓ hs p) (cylinderHeatPointRiesz ℓ hℓ ht q) := by
  have he := cylinderSeparationUnitary.inner_map_map
    (cylinderHeatPointCoefficientVector ℓ hℓ hs p) (cylinderHeatPointCoefficientVector ℓ hℓ ht q)
  rw [lp.inner_eq_tsum] at he
  rw [cylinderHeatKernelSeries]
  apply Eq.trans _ he.symm
  apply tsum_congr
  intro n
  change cylinderModeWeight n p * spinRadialCanonicalKernel ℓ hℓ n (add_pos hs ht) p.1 q.1 * star (cylinderModeWeight n q) =
    inner ℂ (star (cylinderModeWeight n p) • radialModeHeatPointRiesz ℓ hℓ n hs p.1)
      (star (cylinderModeWeight n q) • radialModeHeatPointRiesz ℓ hℓ n ht q.1)
  rw [spinRadialCanonicalKernel_split ℓ hℓ n hs ht]
  simp only [inner_smul_left,inner_smul_right,starRingEnd_apply,star_star]
  ring

theorem cylinderHeatKernelSeries_convolution_integrable {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (p q : CylinderCoordinates) :
    Integrable (fun z => cylinderHeatKernelSeries ℓ hℓ hs p z *
      cylinderHeatKernelSeries ℓ hℓ ht z q) cylinderMeasure := by
  apply (L2.integrable_inner (𝕜 := ℂ) (cylinderHeatPointRiesz ℓ hℓ hs p)
    (cylinderHeatPointRiesz ℓ hℓ ht q)).congr
  filter_upwards [cylinderHeatKernelSeries_row_ae ℓ hℓ hs p,
    cylinderHeatKernelSeries_row_ae ℓ hℓ ht q] with z hz1 hz2
  rw [← cylinderHeatKernelSeries_hermitian ℓ hℓ ht z q,hz1,hz2,star_star]
  simp only [RCLike.inner_apply,starRingEnd_apply]
  ring

/-- Actual absolutely integrable all-point convolution on the original infinite
spin cylinder; no finite volume or supplied kernel-semigroup premise. -/
theorem cylinderHeatKernelSeries_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (p q : CylinderCoordinates) :
    cylinderHeatKernelSeries ℓ hℓ (add_pos hs ht) p q =
      ∫ z, cylinderHeatKernelSeries ℓ hℓ hs p z *
        cylinderHeatKernelSeries ℓ hℓ ht z q ∂cylinderMeasure := by
  rw [cylinderHeatKernelSeries_split ℓ hℓ hs ht,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cylinderHeatKernelSeries_row_ae ℓ hℓ hs p,
    cylinderHeatKernelSeries_row_ae ℓ hℓ ht q] with z hz1 hz2
  rw [← cylinderHeatKernelSeries_hermitian ℓ hℓ ht z q,hz1,hz2,star_star]
  simp only [RCLike.inner_apply,starRingEnd_apply]
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
