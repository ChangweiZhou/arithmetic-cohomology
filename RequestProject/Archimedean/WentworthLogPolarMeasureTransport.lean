module

public import RequestProject.Archimedean.WentworthLogPolarIntegral
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

set_option autoImplicit false

/-! The actual logarithmic polar chart transports a.e. scalar identities.
The positive Jacobian derives nonsingularity, so pulling back the original
L2 representative and its zero-inside constraint does not choose new data. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace ArithCoh.Archimedean.WentworthCollar

/-- The original logarithmic chart's exact positive-density pushforward. -/
theorem logPolar_map_weighted_volume (s : Set Plane) (hs : MeasurableSet s)
    (hstrip : s ⊆ logPolarStrip) :
    Measure.map logPolar ((volume.restrict s).withDensity
      (fun p : Plane => ENNReal.ofReal (Real.exp (2 * p.1)))) =
      volume.restrict (logPolar '' s) := by
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure Plane)
    (f' := fderiv ℝ logPolar) hs.nullMeasurableSet
    (fun p _ => (((contDiff_logPolar 1).differentiable (by norm_num)) p).hasFDerivAt.hasFDerivWithinAt)
    (logPolar_injOn_strip.mono hstrip)
  simpa only [det_fderiv_logPolar, abs_of_pos (Real.exp_pos _)] using h

/-- Integrability also transfers with the literal Jacobian weight. -/
theorem integrableOn_image_logPolar_iff (s : Set Plane) (hs : MeasurableSet s)
    (hstrip : s ⊆ logPolarStrip) (g : Plane → ℝ) :
    IntegrableOn g (logPolar '' s) (volume : Measure Plane) ↔
      IntegrableOn (fun p => Real.exp (2 * p.1) * g (logPolar p)) s volume := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure Plane) (f' := fderiv ℝ logPolar) hs
    (fun p _ => (((contDiff_logPolar 1).differentiable (by norm_num)) p).hasFDerivAt.hasFDerivWithinAt)
    (logPolar_injOn_strip.mono hstrip) g
  simpa only [det_fderiv_logPolar, abs_of_pos (Real.exp_pos _), smul_eq_mul] using h

/-- No planar null set gains positive measure under the actual log-polar
pullback on an injective subchart. This is derived from its positive Jacobian. -/
theorem logPolar_quasiMeasurePreserving (s : Set Plane) (hs : MeasurableSet s)
    (hstrip : s ⊆ logPolarStrip) :
    Measure.QuasiMeasurePreserving logPolar (volume.restrict s) (volume : Measure Plane) := by
  let J : Plane → ℝ≥0∞ := fun p => ENNReal.ofReal (Real.exp (2 * p.1))
  have hJ : Measurable J :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable
  have hMP : MeasurePreserving logPolar ((volume.restrict s).withDensity J)
      (volume.restrict (logPolar '' s)) :=
    ⟨(contDiff_logPolar 1).continuous.measurable, logPolar_map_weighted_volume s hs hstrip⟩
  have hAC : volume.restrict s ≪ (volume.restrict s).withDensity J :=
    withDensity_absolutelyContinuous' hJ.aemeasurable
      (Filter.Eventually.of_forall (fun p =>
        (ENNReal.ofReal_pos.mpr (Real.exp_pos (2 * p.1))).ne'))
  exact (hMP.quasiMeasurePreserving.mono_left hAC).mono_right
    Measure.absolutelyContinuous_restrict

/-- Equality of original planar representatives is retained a.e. on the
literal logarithmic coordinate set. -/
theorem logPullback_ae_eq (s : Set Plane) (hs : MeasurableSet s)
    (hstrip : s ⊆ logPolarStrip) {u v : Plane → ℝ}
    (h : u =ᵐ[volume] v) :
    logPullback u =ᵐ[volume.restrict s] logPullback v :=
  (logPolar_quasiMeasurePreserving s hs hstrip).ae_eq h

end ArithCoh.Archimedean.WentworthCollar
end
