module

public import RequestProject.Archimedean.WentworthLogPolarMeasureTransport
public import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

/-! The literal logarithmic pullback of an arbitrary planar L² representative
is L² on every injective subchart bounded away from radius zero. Its norm
bound is derived from the actual Jacobian; smoothness is not assumed. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ArithCoh.Archimedean.WentworthCollar

/-- The inverse Jacobian is uniformly bounded on the actual radial subchart. -/
private theorem logPolar_sq_le_weighted
    (u : Plane → ℝ) (a : ℝ) {p : Plane} (hp : a ≤ p.1) :
    (logPullback u p) ^ 2 ≤
      Real.exp (-2 * a) * (Real.exp (2 * p.1) * (u (logPolar p)) ^ 2) := by
  have hweight : 1 ≤ Real.exp (-2 * a) * Real.exp (2 * p.1) := by
    rw [← Real.exp_add, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    (logPullback u p) ^ 2 ≤
        (Real.exp (-2 * a) * Real.exp (2 * p.1)) * (u (logPolar p)) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hweight
    _ = _ := by ring

/-- Genuine L² data pull back through the original nonlinear coordinate map.
The radial lower bound is geometric, and no pullback integrability premise is
required. -/
theorem logPullback_memLp_on_strip
    {u : Plane → ℝ} (hu : MemLp u 2 (volume : Measure Plane))
    (s : Set Plane) (hs : MeasurableSet s) (hstrip : s ⊆ logPolarStrip)
    (a : ℝ) (ha : ∀ p ∈ s, a ≤ p.1) :
    MemLp (logPullback u) 2 (volume.restrict s) := by
  have hmeas : AEStronglyMeasurable (logPullback u) (volume.restrict s) :=
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      (logPolar_quasiMeasurePreserving s hs hstrip)
  have hweighted : IntegrableOn
      (fun p => Real.exp (2 * p.1) * (u (logPolar p)) ^ 2) s volume :=
    (integrableOn_image_logPolar_iff s hs hstrip (fun q => (u q) ^ 2)).mp
      hu.integrable_sq.integrableOn
  apply (memLp_two_iff_integrable_sq hmeas).mpr
  apply (hweighted.const_mul (Real.exp (-2 * a))).mono' (hmeas.pow 2)
  filter_upwards [ae_restrict_mem hs] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact logPolar_sq_le_weighted u a (ha p hp)

/-- The literal pulled-back squared mass is bounded by the original planar
L² mass, with the exact inverse radial Jacobian constant. -/
theorem logPullback_sq_integral_le
    {u : Plane → ℝ} (hu : MemLp u 2 (volume : Measure Plane))
    (s : Set Plane) (hs : MeasurableSet s) (hstrip : s ⊆ logPolarStrip)
    (a : ℝ) (ha : ∀ p ∈ s, a ≤ p.1) :
    (∫ p in s, (logPullback u p) ^ 2) ≤
      Real.exp (-2 * a) * ∫ q, (u q) ^ 2 := by
  have hsmall := (logPullback_memLp_on_strip hu s hs hstrip a ha).integrable_sq
  have hweighted : IntegrableOn
      (fun p => Real.exp (2 * p.1) * (u (logPolar p)) ^ 2) s volume :=
    (integrableOn_image_logPolar_iff s hs hstrip (fun q => (u q) ^ 2)).mp
      hu.integrable_sq.integrableOn
  calc
    (∫ p in s, (logPullback u p) ^ 2) ≤
        ∫ p in s, Real.exp (-2 * a) *
          (Real.exp (2 * p.1) * (u (logPolar p)) ^ 2) := by
      apply integral_mono_ae hsmall (hweighted.const_mul _)
      filter_upwards [ae_restrict_mem hs] with p hp
      exact logPolar_sq_le_weighted u a (ha p hp)
    _ = Real.exp (-2 * a) * ∫ q in logPolar '' s, (u q) ^ 2 := by
      rw [integral_const_mul, integral_image_logPolar s hs hstrip]
    _ ≤ Real.exp (-2 * a) * ∫ q, (u q) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hu.integrable_sq
          (Filter.Eventually.of_forall (fun q => sq_nonneg (u q))))
        (Real.exp_pos _).le

end ArithCoh.Archimedean.WentworthCollar
end
