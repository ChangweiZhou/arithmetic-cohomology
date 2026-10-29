module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatKernelAction
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Genuine measurable support projections on the original cylinder L2 space. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (A : Set CylinderCoordinates) (hA : MeasurableSet A)

def cylinderIndicatorLinear : CylinderL2 →ₗ[ℂ] CylinderL2 where
  toFun u := ((Lp.memLp u).indicator hA).toLp (A.indicator u)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [((Lp.memLp (u + v)).indicator hA).coeFn_toLp,
      ((Lp.memLp u).indicator hA).coeFn_toLp,((Lp.memLp v).indicator hA).coeFn_toLp,
      Lp.coeFn_add u v,Lp.coeFn_add (((Lp.memLp u).indicator hA).toLp (A.indicator u))
        (((Lp.memLp v).indicator hA).toLp (A.indicator v))] with p h1 h2 h3 h4 h5
    rw [h1,h5,Pi.add_apply,h2,h3]
    by_cases hp : p ∈ A
    · simp only [indicator_of_mem hp,h4,Pi.add_apply]
    · simp only [indicator_of_notMem hp,zero_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [((Lp.memLp (c • u)).indicator hA).coeFn_toLp,
      ((Lp.memLp u).indicator hA).coeFn_toLp,Lp.coeFn_smul c u,
      Lp.coeFn_smul c (((Lp.memLp u).indicator hA).toLp (A.indicator u))] with p h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h4,Pi.smul_apply,h2]
    by_cases hp : p ∈ A
    · simp only [indicator_of_mem hp,h3,Pi.smul_apply]
    · simp only [indicator_of_notMem hp,smul_zero]

theorem cylinderIndicatorLinear_ae (u : CylinderL2) :
    (cylinderIndicatorLinear A hA u : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure] A.indicator u :=
  ((Lp.memLp u).indicator hA).coeFn_toLp

theorem cylinderIndicatorLinear_norm (u : CylinderL2) : ‖cylinderIndicatorLinear A hA u‖ ≤ ‖u‖ := by
  have hh : ‖cylinderIndicatorLinear A hA u‖ ≤ 1 * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [cylinderIndicatorLinear_ae A hA u] with p hp
    rw [hp]
    by_cases ha : p ∈ A
    · simp only [indicator_of_mem ha,one_mul,le_refl]
    · simp only [indicator_of_notMem ha,norm_zero,one_mul]
      exact norm_nonneg _
  simpa only [one_mul] using hh

def cylinderIndicatorProjection : CylinderL2 →L[ℂ] CylinderL2 :=
  (cylinderIndicatorLinear A hA).mkContinuous 1 (fun u => by simpa only [one_mul] using cylinderIndicatorLinear_norm A hA u)

theorem cylinderIndicatorProjection_ae (u : CylinderL2) :
    (cylinderIndicatorProjection A hA u : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure] A.indicator u :=
  cylinderIndicatorLinear_ae A hA u

theorem cylinderIndicatorProjection_norm (u : CylinderL2) :
    ‖cylinderIndicatorProjection A hA u‖ ≤ ‖u‖ := cylinderIndicatorLinear_norm A hA u

end ArithCoh.Jorgenson.Degeneration.Spin
