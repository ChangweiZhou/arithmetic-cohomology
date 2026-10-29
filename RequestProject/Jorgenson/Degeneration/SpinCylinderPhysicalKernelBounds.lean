module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderPhysicalHeatKernel
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatKernelBounds
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatKernelMeasurability

/-! # Actual spin metric-measure kernel normalization and length bounds -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)

theorem physicalCylinderHeatKernel_measurable :
    Measurable (Function.uncurry (physicalCylinderHeatKernel ℓ hℓ ht)) :=
  (cylinderHeatKernelSeries_measurable ℓ hℓ ht).div_const _

theorem cylinderHeatKernelSeries_row_memLp (p : CylinderCoordinates) :
    MemLp (cylinderHeatKernelSeries ℓ hℓ ht p) 2 cylinderMeasure :=
  (memLp_congr_ae (cylinderHeatKernelSeries_row_ae ℓ hℓ ht p)).mpr
    (Lp.memLp (cylinderHeatPointRiesz ℓ hℓ ht p)).star

theorem physicalCylinderHeatKernel_row_memLp (p : CylinderCoordinates) :
    MemLp (physicalCylinderHeatKernel ℓ hℓ ht p) 2 physicalCylinderMeasure := by
  have he : physicalCylinderHeatKernel ℓ hℓ ht p =
      fun q => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * cylinderHeatKernelSeries ℓ hℓ ht p q := by
    funext q
    unfold physicalCylinderHeatKernel
    rw [div_eq_mul_inv,mul_comm]
  rw [he]
  simpa only [Pi.smul_apply,smul_eq_mul] using
    ((cylinderHeatKernelSeries_row_memLp ℓ hℓ ht p).const_smul
      (((2 * Real.pi : ℝ) : ℂ)⁻¹)).smul_measure spinMassScale_ne_top

theorem physicalCylinderHeatKernel_normalization (p q : CylinderCoordinates) :
    ((2 * Real.pi : ℝ) : ℂ) * physicalCylinderHeatKernel ℓ hℓ ht p q =
      cylinderHeatKernelSeries ℓ hℓ ht p q := by
  unfold physicalCylinderHeatKernel
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos (by norm_num) Real.pi_pos).ne'
  field_simp

theorem physicalCylinderHeatKernel_diagonal_nonneg (p : CylinderCoordinates) :
    0 ≤ (physicalCylinderHeatKernel ℓ hℓ ht p p).re := by
  rw [physicalCylinderHeatKernel,cylinderHeatKernelSeries_diagonal,← Complex.ofReal_div,Complex.ofReal_re]
  exact div_nonneg (sq_nonneg _) (mul_pos (by norm_num) Real.pi_pos).le

/-- The SAME original metric-weighted spin kernel with its ACTUAL mass measure
has a produced compact-window length² bound; the constant is independent of ℓ. -/
theorem physicalCylinderHeatKernel_length_bound (m : ℕ) (p q : CylinderCoordinates)
    (hp : |p.1| ≤ radialScale m) (hq : |q.1| ≤ radialScale m) :
    ‖physicalCylinderHeatKernel ℓ hℓ ht p q‖ ≤
      (ℓ ^ 2 * cylinderHeatWindowBound m t) / (2 * Real.pi) := by
  rw [physicalCylinderHeatKernel,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  exact (div_le_div_iff_of_pos_right (mul_pos (by norm_num) Real.pi_pos)).mpr
    (cylinderHeatKernelSeries_length_bound ℓ hℓ ht m p q hp hq)

end ArithCoh.Jorgenson.Degeneration.Spin
