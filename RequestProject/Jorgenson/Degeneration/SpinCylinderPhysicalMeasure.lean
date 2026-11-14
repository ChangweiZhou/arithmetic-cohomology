module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderSmoothEnergy
public import RequestProject.Jorgenson.Degeneration.SpinComplexRadialPullback
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The actual spin-frame metric times the Fermi area measure -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace ENNReal

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

/-- Squared norm of the genuine holomorphic logarithmic half-frame in Fermi coordinates. -/
def fermiSpinFrameMetric (ℓ r : ℝ) : ℝ := 2 * Real.pi / warp ℓ r

theorem fermiSpinFrameMetric_actual {a : ℝ} (ha : 0 < a) (r : ℝ) :
    fermiSpinFrameMetric (2 * Real.pi * a) r = logFrameMetric a (orientedCoordinate a r) := by
  rw [oriented_frameMetric ha.ne']
  unfold fermiSpinFrameMetric warp
  field_simp

theorem fermiSpinFrameMetric_mul_area {ℓ : ℝ} (hℓ : ℓ ≠ 0) (r : ℝ) :
    fermiSpinFrameMetric ℓ r * warp ℓ r = 2 * Real.pi := by
  exact div_mul_cancel₀ _ (mul_ne_zero hℓ (Real.cosh_pos r).ne')

def spinMassScale : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi)

theorem spinMassScale_ne_zero : spinMassScale ≠ 0 := by
  exact (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne'

theorem spinMassScale_ne_top : spinMassScale ≠ ⊤ := ENNReal.ofReal_ne_top

def physicalCylinderMeasure : Measure CylinderCoordinates := spinMassScale • cylinderMeasure

/-- The actual geometric spin density gives precisely this constant-scaled measure. -/
theorem physicalCylinderMeasure_eq_metric_density {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    cylinderMeasure.withDensity (fun p =>
      ENNReal.ofReal (fermiSpinFrameMetric ℓ p.1 * warp ℓ p.1)) = physicalCylinderMeasure := by
  simp only [fermiSpinFrameMetric_mul_area hℓ]
  exact withDensity_const _

abbrev PhysicalCylinderL2 := Lp ℂ 2 physicalCylinderMeasure

theorem physicalCylinder_ae_iff {P : CylinderCoordinates → Prop} :
    (∀ᵐ p ∂physicalCylinderMeasure, P p) ↔ ∀ᵐ p ∂cylinderMeasure, P p :=
  Measure.ae_ennreal_smul_measure_iff spinMassScale_ne_zero

theorem physicalCylinder_memLp_flat (f : PhysicalCylinderL2) :
    MemLp f 2 cylinderMeasure := by
  apply (Lp.memLp f).of_measure_le_smul (c := spinMassScale⁻¹)
    (ENNReal.inv_ne_top.mpr spinMassScale_ne_zero)
  change cylinderMeasure ≤ spinMassScale⁻¹ • (spinMassScale • cylinderMeasure)
  rw [smul_smul, ENNReal.inv_mul_cancel spinMassScale_ne_zero spinMassScale_ne_top, one_smul]

theorem physicalCylinder_norm_sq (f : PhysicalCylinderL2) :
    ‖f‖ ^ 2 = (2 * Real.pi) * ∫ p, ‖f p‖ ^ 2 ∂cylinderMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]
  change (∫ p, ‖f p‖ ^ 2 ∂(spinMassScale • cylinderMeasure)) = _
  rw [integral_smul_measure]
  simp [spinMassScale, Real.pi_pos.le]

end ArithCoh.Jorgenson.Degeneration.Spin
