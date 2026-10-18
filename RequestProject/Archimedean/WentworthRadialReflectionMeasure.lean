module

public import RequestProject.Archimedean.WentworthRadialOddTests
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false

/-! The actual logarithmic radial reflection preserves planar Lebesgue
measure. Its change of variables and the literal first derivatives of an
antisymmetric test supply the signs in weak odd reflection. -/

@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ArithCoh.Archimedean.WentworthCollar

/-- Exact measure preservation of reflection in the line t=b. -/
theorem radialReflect_measurePreserving (b : ℝ) :
    MeasurePreserving (radialReflect b) (volume : Measure Plane) volume := by
  change MeasurePreserving (fun p : Plane => (2 * b - p.1, p.2))
    ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume)
  exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * b)).prod
    (MeasurePreserving.id (volume : Measure ℝ))

/-- Change of variables for the literal reflection, including arbitrary
Bochner functions under the library's integral convention. -/
theorem integral_radialReflect (b : ℝ) (f : Plane → ℝ) :
    (∫ p, f (radialReflect b p)) = ∫ p, f p :=
  (radialReflect_measurePreserving b).integral_comp
    (radialReflectionHomeomorph b).toMeasurableEquiv.measurableEmbedding f

/-- On an actual reflection-invariant coordinate region, the restricted
area measure is preserved as well. -/
theorem radialReflect_restrict_measurePreserving (b : ℝ) (s : Set Plane)
    (hR : radialReflect b ⁻¹' s = s) :
    MeasurePreserving (radialReflect b) (volume.restrict s) (volume.restrict s) := by
  simpa only [hR] using (radialReflect_measurePreserving b).restrict_preimage_emb
    (radialReflectionHomeomorph b).toMeasurableEquiv.measurableEmbedding s

/-- Literal change of variables on the same invariant collar. -/
theorem integral_radialReflect_restrict (b : ℝ) (s : Set Plane)
    (hR : radialReflect b ⁻¹' s = s) (f : Plane → ℝ) :
    (∫ p in s, f (radialReflect b p)) = ∫ p in s, f p :=
  (radialReflect_restrict_measurePreserving b s hR).integral_comp
    (radialReflectionHomeomorph b).toMeasurableEquiv.measurableEmbedding f

/-- The reflected normal derivative changes sign, so antisymmetrization
adds the two actual normal derivatives. -/
theorem dx_radialOddTest (b : ℝ) {φ : Plane → ℝ}
    (hφ : Differentiable ℝ φ) (p : Plane) :
    dx (radialOddTest b φ) p = dx φ p + dx φ (radialReflect b p) := by
  have hR : Differentiable ℝ (radialReflectField b φ) :=
    hφ.comp ((radialReflect_contDiff b).differentiable (by norm_num))
  change fderiv ℝ (fun q => φ q - radialReflectField b φ q) p (1, 0) = _
  rw [fderiv_fun_sub (hφ p) (hR p), ContinuousLinearMap.sub_apply]
  change dx φ p - dx (radialReflectField b φ) p = _
  simpa only [dx_radialReflectField b hφ p.1 p.2, sub_neg_eq_add, radialReflect]

/-- Tangential differentiation commutes with radial reflection. -/
theorem dy_radialOddTest (b : ℝ) {φ : Plane → ℝ}
    (hφ : Differentiable ℝ φ) (p : Plane) :
    dy (radialOddTest b φ) p = dy φ p - dy φ (radialReflect b p) := by
  have hR : Differentiable ℝ (radialReflectField b φ) :=
    hφ.comp ((radialReflect_contDiff b).differentiable (by norm_num))
  change fderiv ℝ (fun q => φ q - radialReflectField b φ q) p (0, 1) = _
  rw [fderiv_fun_sub (hφ p) (hR p), ContinuousLinearMap.sub_apply]
  change dy φ p - dy (radialReflectField b φ) p = _
  simpa only [dy_radialReflectField b hφ p.1 p.2, radialReflect]

end ArithCoh.Archimedean.WentworthCollar
end
