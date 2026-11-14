module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSourceDerivativeSquare

/-! Explicit finite-strip bound for the actual source-localized heat square sum. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
local instance cylinderSourceBoundSigmaFinite : SigmaFinite cylinderMeasure := by
  unfold cylinderMeasure
  infer_instance

theorem cylinderSourceHeat_basis_square_bound (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W c e : ℝ} (hW : 0 ≤ W) (hce : c ≤ e)
    (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ CylinderL2) :
    (∑' i, ‖cylinderHeatPositiveTime ℓ hℓ t
      (cylinderIndicatorProjection (cylinderRadialSlab c e)
        (cylinderRadialSlab_measurable c e) (b i))‖ ^ 2) ≤
      (e - c) * cylinderMovingGaussianConstant W (t + t) := by
  have hh := (cylinderLocalizedHeatBlock_basis_hasSum ℓ hℓ ht univ MeasurableSet.univ
    (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e) b
    (cylinderLocalizedHeatKernel_source_memLp ℓ hℓ ht hW hB)).tsum_eq
  simp only [cylinderLocalizedHeatBlock,ContinuousLinearMap.comp_apply,
    cylinderIndicatorProjection_univ_apply] at hh
  rw [hh]
  have hi := cylinderHeatKernelSeries_source_square_integrable ℓ hℓ ht hW hB
  have he : (fun z : CylinderCoordinates × CylinderCoordinates =>
      ‖cylinderLocalizedHeatKernel ℓ hℓ ht univ (cylinderRadialSlab c e) z.1 z.2‖ ^ 2) =
    (univ ×ˢ cylinderRadialSlab c e).indicator
      (fun z => ‖cylinderHeatKernelSeries ℓ hℓ ht z.1 z.2‖ ^ 2) := by
    funext z
    by_cases hz : z ∈ univ ×ˢ cylinderRadialSlab c e
    · simp only [cylinderLocalizedHeatKernel,indicator_of_mem hz]
      rfl
    · simp only [cylinderLocalizedHeatKernel,indicator_of_notMem hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [he,integral_indicator (MeasurableSet.univ.prod (cylinderRadialSlab_measurable c e)),
    ← Measure.prod_restrict,Measure.restrict_univ,integral_prod _ hi,
    integral_integral_swap hi]
  simp_rw [cylinderHeatKernelSeries_column_square_integral]
  have hri := hi.swap.integral_prod_left
  change Integrable (fun q => ∫ p, ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ^ 2 ∂cylinderMeasure)
    (cylinderMeasure.restrict (cylinderRadialSlab c e)) at hri
  simp_rw [cylinderHeatKernelSeries_column_square_integral] at hri
  calc
    _ ≤ ∫ _ in cylinderRadialSlab c e, cylinderMovingGaussianConstant W (t + t) ∂cylinderMeasure := by
      apply integral_mono_ae hri (integrable_const _)
      filter_upwards [ae_restrict_mem (cylinderRadialSlab_measurable c e)] with q hq
      exact cylinderHeatPointRiesz_square_le_moving ℓ hℓ ht hW q (hB _ hq.1)
    _ = _ := by
      rw [integral_const,measureReal_def,Measure.restrict_apply_univ,cylinderRadialSlab_measure,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hce),smul_eq_mul]

end ArithCoh.Jorgenson.Degeneration.Spin
