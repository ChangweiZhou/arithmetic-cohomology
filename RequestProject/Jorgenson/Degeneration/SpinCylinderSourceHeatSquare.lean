module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderLocalizedBasisSquare

/-! Genuine source-localized heat square integrability with the receiving
variable on the ENTIRE infinite cylinder. No finite-volume cylinder premise. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

local instance cylinderSourceSigmaFinite : SigmaFinite cylinderMeasure := by
  unfold cylinderMeasure
  infer_instance

theorem cylinderHeatKernelSeries_column_ae (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t) (q : CylinderCoordinates) :
    (fun p => cylinderHeatKernelSeries ℓ hℓ ht p q) =ᵐ[cylinderMeasure] cylinderHeatPointRiesz ℓ hℓ ht q := by
  filter_upwards [cylinderHeatKernelSeries_row_ae ℓ hℓ ht q] with p hp
  rw [← cylinderHeatKernelSeries_hermitian ℓ hℓ ht p q,hp,star_star]

theorem cylinderHeatKernelSeries_column_square_integrable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (q : CylinderCoordinates) :
    Integrable (fun p => ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ^ 2) cylinderMeasure := by
  have hm : MemLp (fun p => cylinderHeatKernelSeries ℓ hℓ ht p q) 2 cylinderMeasure :=
    (memLp_congr_ae (cylinderHeatKernelSeries_column_ae ℓ hℓ ht q)).mpr (Lp.memLp (cylinderHeatPointRiesz ℓ hℓ ht q))
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

theorem cylinderHeatKernelSeries_column_square_integral (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (q : CylinderCoordinates) :
    (∫ p, ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ^ 2 ∂cylinderMeasure) =
      ‖cylinderHeatPointRiesz ℓ hℓ ht q‖ ^ 2 := by
  rw [ArithCoh.Archimedean.complexL2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [cylinderHeatKernelSeries_column_ae ℓ hℓ ht q] with p hp
  rw [hp]

theorem cylinderHeatPointRiesz_square_le_moving (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W : ℝ} (hW : 0 ≤ W) (q : CylinderCoordinates)
    (hq : |Cylinder.warp ℓ q.1| ≤ W) :
    ‖cylinderHeatPointRiesz ℓ hℓ ht q‖ ^ 2 ≤ cylinderMovingGaussianConstant W (t + t) := by
  have hd := cylinderHeatKernelSeries_diagonal ℓ hℓ (add_pos ht ht) q
  have he : (t + t) / 2 = t := by ring
  simp only [he] at hd
  have hb := cylinderHeatKernelSeries_moving_gaussian ℓ hℓ (add_pos ht ht) hW q q hq hq
  rw [hd,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hb
  simpa only [sub_self,zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one] using hb

theorem cylinderHeatKernelSeries_source_square_integrable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W c e : ℝ} (hW : 0 ≤ W)
    (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W) :
    Integrable (fun z : CylinderCoordinates × CylinderCoordinates => ‖cylinderHeatKernelSeries ℓ hℓ ht z.1 z.2‖ ^ 2)
      (cylinderMeasure.prod (cylinderMeasure.restrict (cylinderRadialSlab c e))) := by
  have hm : Measurable (fun z : CylinderCoordinates × CylinderCoordinates =>
      ‖cylinderHeatKernelSeries ℓ hℓ ht z.2 z.1‖ ^ 2) := by
    have he : (fun z : CylinderCoordinates × CylinderCoordinates =>
        ‖cylinderHeatKernelSeries ℓ hℓ ht z.2 z.1‖ ^ 2) =
      (fun z : CylinderCoordinates × CylinderCoordinates =>
        ‖cylinderHeatKernelSeries ℓ hℓ ht z.1 z.2‖ ^ 2) := by
      funext z
      rw [← cylinderHeatKernelSeries_hermitian ℓ hℓ ht z.2 z.1, norm_star]
    rw [he]
    exact (cylinderHeatKernelSeries_measurable ℓ hℓ ht).norm.pow_const 2
  have hs : Integrable (fun z : CylinderCoordinates × CylinderCoordinates =>
      ‖cylinderHeatKernelSeries ℓ hℓ ht z.2 z.1‖ ^ 2)
      ((cylinderMeasure.restrict (cylinderRadialSlab c e)).prod cylinderMeasure) := by
    apply (integrable_prod_iff (μ := cylinderMeasure.restrict (cylinderRadialSlab c e))
      (ν := cylinderMeasure) hm.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun q => cylinderHeatKernelSeries_column_square_integrable ℓ hℓ ht q
    · apply (integrable_const (cylinderMovingGaussianConstant W (t + t))).mono'
        hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (cylinderRadialSlab_measurable c e)] with q hq
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      rw [Real.norm_of_nonneg (integral_nonneg (fun p => sq_nonneg _)),cylinderHeatKernelSeries_column_square_integral]
      exact cylinderHeatPointRiesz_square_le_moving ℓ hℓ ht hW q (hB _ hq.1)
  exact hs.swap

theorem cylinderLocalizedHeatKernel_source_memLp (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W c e : ℝ} (hW : 0 ≤ W)
    (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W) :
    MemLp (Function.uncurry (cylinderLocalizedHeatKernel ℓ hℓ ht univ (cylinderRadialSlab c e))) 2
      (cylinderMeasure.prod cylinderMeasure) := by
  have hr : MemLp (Function.uncurry (cylinderHeatKernelSeries ℓ hℓ ht)) 2
      (cylinderMeasure.prod (cylinderMeasure.restrict (cylinderRadialSlab c e))) :=
    (memLp_two_iff_integrable_sq_norm (cylinderHeatKernelSeries_measurable ℓ hℓ ht).aestronglyMeasurable).mpr
      (cylinderHeatKernelSeries_source_square_integrable ℓ hℓ ht hW hB)
  have he : cylinderMeasure.prod (cylinderMeasure.restrict (cylinderRadialSlab c e)) =
      (cylinderMeasure.prod cylinderMeasure).restrict (univ ×ˢ cylinderRadialSlab c e) := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := cylinderMeasure) (ν := cylinderMeasure) univ (cylinderRadialSlab c e))
  rw [he] at hr
  exact (memLp_indicator_iff_restrict (MeasurableSet.univ.prod (cylinderRadialSlab_measurable c e))).mpr hr

end ArithCoh.Jorgenson.Degeneration.Spin
