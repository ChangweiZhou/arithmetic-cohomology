module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSeparatedSquareIntegral

/-! Exact original metric-mass normalization of the literal heat square block.
Both physical measures contribute their ACTUAL 2pi factor, cancelling the
physical kernel's squared factor. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem physicalCylinderHeatKernel_square_normalization (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (A B : Set CylinderCoordinates) :
    (∫ p in A, ∫ q in B, ‖physicalCylinderHeatKernel ℓ hℓ ht p q‖ ^ 2
      ∂physicalCylinderMeasure ∂physicalCylinderMeasure) =
    ∫ p in A, ∫ q in B, ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ^ 2
      ∂cylinderMeasure ∂cylinderMeasure := by
  have ha : (0 : ℝ) < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hk (p q : CylinderCoordinates) : ‖physicalCylinderHeatKernel ℓ hℓ ht p q‖ ^ 2 =
      (2 * Real.pi)⁻¹ ^ 2 * ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ^ 2 := by
    rw [physicalCylinderHeatKernel,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_pow]
    ring
  simp_rw [hk]
  change (∫ p in A, ∫ q in B, (2 * Real.pi)⁻¹ ^ 2 * ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ^ 2
    ∂(spinMassScale • cylinderMeasure) ∂(spinMassScale • cylinderMeasure)) = _
  simp_rw [Measure.restrict_smul,integral_smul_measure,integral_const_mul]
  simp only [spinMassScale,ENNReal.toReal_ofReal ha.le,smul_eq_mul]
  simp_rw [integral_const_mul]
  field_simp

theorem physicalCylinderHeatKernel_separated_square_integral_bound (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W d a b c e : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d)
    (hab : a ≤ b) (hce : c ≤ e) (hgap : b + d ≤ c)
    (hA : ∀ r ∈ Icc a b, |Cylinder.warp ℓ r| ≤ W)
    (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W) :
    (∫ p in cylinderRadialSlab a b, ∫ q in cylinderRadialSlab c e,
      ‖physicalCylinderHeatKernel ℓ hℓ ht p q‖ ^ 2 ∂physicalCylinderMeasure ∂physicalCylinderMeasure) ≤
      (b - a) * (e - c) * (cylinderMovingGaussianConstant W t * Real.exp (-d ^ 2 / (16 * t))) ^ 2 := by
  rw [physicalCylinderHeatKernel_square_normalization]
  exact cylinderHeatKernelSeries_separated_square_integral_bound ℓ hℓ ht hW hd hab hce hgap hA hB

end ArithCoh.Jorgenson.Degeneration.Spin
