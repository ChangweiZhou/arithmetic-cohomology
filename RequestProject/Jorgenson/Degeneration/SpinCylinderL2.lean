module

public import RequestProject.Jorgenson.Degeneration.SpinAngularReconstruction
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Actual product L² space for Fermi spin coefficients

The angular measure is the actual Lebesgue fundamental-turn measure, proved
to have mass one. The product with radial Lebesgue measure constructs the
coefficient Hilbert space and its isometric radial pullback. The later mode
maps multiply by the actual anti-periodic angular functions.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

local instance cylinderPeriodPositive : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

instance angularMeasureProbability : IsProbabilityMeasure angularMeasure := by
  rw [← circleInterval_measurePreserving.map_eq]
  exact Measure.isProbabilityMeasure_map circleIntervalEquiv.measurable.aemeasurable

abbrev CylinderCoordinates := ℝ × AngularInterval

def cylinderMeasure : Measure CylinderCoordinates := (volume : Measure ℝ).prod angularMeasure

abbrev CylinderL2 := Lp ℂ 2 cylinderMeasure

theorem cylinderFst_measurePreserving : MeasurePreserving Prod.fst cylinderMeasure
    (volume : Measure ℝ) := measurePreserving_fst

/-- Actual radial pullback to the product coefficient space. -/
def radialLift : RadialL2 →ₗᵢ[ℂ] CylinderL2 :=
  Lp.compMeasurePreservingₗᵢ (𝕜 := ℂ) Prod.fst cylinderFst_measurePreserving

theorem coeFn_radialLift (f : RadialL2) :
    (radialLift f : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure] fun p => f p.1 :=
  Lp.coeFn_compMeasurePreserving f cylinderFst_measurePreserving

/-- The actual anti-periodic angular factor on the Fermi product chart. -/
def cylinderModeWeight (n : ℤ) (p : CylinderCoordinates) : ℂ :=
  Cylinder.angularMode n (1 / 2) p.2.val

theorem cylinderModeWeight_norm (n : ℤ) (p : CylinderCoordinates) :
    ‖cylinderModeWeight n p‖ = 1 := Cylinder.angularMode_norm _ _ _

theorem cylinderModeWeight_continuous (n : ℤ) : Continuous (cylinderModeWeight n) := by
  have hc : Continuous (Cylinder.angularMode n (1 / 2)) :=
    continuous_iff_continuousAt.mpr (fun θ => (Cylinder.angularMode_deriv n (1 / 2) θ).continuousAt)
  exact hc.comp (continuous_subtype_val.comp continuous_snd)

theorem cylinderMode_memLp (n : ℤ) (f : RadialL2) :
    MemLp (fun p : CylinderCoordinates => cylinderModeWeight n p * f p.1) 2 cylinderMeasure := by
  have hf := (Lp.memLp f).comp_measurePreserving cylinderFst_measurePreserving
  apply hf.of_le
    ((cylinderModeWeight_continuous n).aestronglyMeasurable.mul
      (((Lp.stronglyMeasurable f).comp_measurable measurable_fst).aestronglyMeasurable))
  exact Eventually.of_forall (fun p => by
    change ‖cylinderModeWeight n p * f p.1‖ ≤ ‖f p.1‖
    rw [norm_mul, cylinderModeWeight_norm, one_mul])

end ArithCoh.Jorgenson.Degeneration.Spin
