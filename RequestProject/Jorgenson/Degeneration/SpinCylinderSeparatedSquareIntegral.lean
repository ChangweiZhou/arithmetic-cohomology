module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSeparatedGaussian

/-! Literal square-integrable original heat blocks between separated finite
collar strips. These are the model Hilbert-Schmidt integrals used in gluing. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

def cylinderRadialSlab (a b : ℝ) : Set CylinderCoordinates := Icc a b ×ˢ univ

theorem cylinderRadialSlab_measurable (a b : ℝ) : MeasurableSet (cylinderRadialSlab a b) :=
  measurableSet_Icc.prod MeasurableSet.univ

theorem cylinderRadialSlab_measure (a b : ℝ) :
    cylinderMeasure (cylinderRadialSlab a b) = ENNReal.ofReal (b - a) := by
  rw [cylinderMeasure,cylinderRadialSlab,Measure.prod_prod,Real.volume_Icc,measure_univ,mul_one]

instance cylinderRadialSlab_finite (a b : ℝ) : IsFiniteMeasure (cylinderMeasure.restrict (cylinderRadialSlab a b)) :=
  isFiniteMeasure_restrict.mpr (by rw [cylinderRadialSlab_measure]; exact ENNReal.ofReal_ne_top)

theorem cylinderHeatKernelSeries_separated_square_integrable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W d a b c e : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d)
    (hgap : b + d ≤ c)
    (hA : ∀ r ∈ Icc a b, |warp ℓ r| ≤ W) (hB : ∀ s ∈ Icc c e, |warp ℓ s| ≤ W) :
    Integrable (fun z : CylinderCoordinates × CylinderCoordinates =>
      ‖cylinderHeatKernelSeries ℓ hℓ ht z.1 z.2‖ ^ 2)
      ((cylinderMeasure.restrict (cylinderRadialSlab a b)).prod
        (cylinderMeasure.restrict (cylinderRadialSlab c e))) := by
  let C := cylinderMovingGaussianConstant W t * Real.exp (-d ^ 2 / (16 * t))
  have hC : 0 ≤ C := mul_nonneg (cylinderMovingGaussianConstant_nonneg W ht) (Real.exp_pos _).le
  have hm : Measurable (fun z : CylinderCoordinates × CylinderCoordinates =>
      ‖cylinderHeatKernelSeries ℓ hℓ ht z.1 z.2‖ ^ 2) :=
    (cylinderHeatKernelSeries_measurable ℓ hℓ ht).norm.pow_const 2
  apply (integrable_const (C ^ 2)).mono' hm.aestronglyMeasurable
  have hp : ∀ᵐ z : CylinderCoordinates × CylinderCoordinates
      ∂(cylinderMeasure.restrict (cylinderRadialSlab a b)).prod (cylinderMeasure.restrict (cylinderRadialSlab c e)),
      z.1 ∈ cylinderRadialSlab a b ∧ z.2 ∈ cylinderRadialSlab c e := by
    apply (Measure.ae_prod_iff_ae_ae
      (((cylinderRadialSlab_measurable a b).preimage measurable_fst).inter
        ((cylinderRadialSlab_measurable c e).preimage measurable_snd))).mpr
    filter_upwards [ae_restrict_mem (cylinderRadialSlab_measurable a b)] with p hp
    filter_upwards [ae_restrict_mem (cylinderRadialSlab_measurable c e)] with q hq
    exact ⟨hp,hq⟩
  filter_upwards [hp] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply (sq_le_sq₀ (norm_nonneg _) hC).mpr
  apply cylinderHeatKernelSeries_separated_gaussian ℓ hℓ ht hW hd z.1 z.2
    (hA _ hz.1.1) (hB _ hz.2.1)
  have hs : d ≤ z.2.1 - z.1.1 := by linarith [hz.1.1.2,hz.2.1.1]
  exact hs.trans (le_abs_self _)

theorem cylinderHeatKernelSeries_separated_square_integral_bound (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W d a b c e : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d)
    (hab : a ≤ b) (hce : c ≤ e) (hgap : b + d ≤ c)
    (hA : ∀ r ∈ Icc a b, |warp ℓ r| ≤ W) (hB : ∀ s ∈ Icc c e, |warp ℓ s| ≤ W) :
    (∫ p in cylinderRadialSlab a b, ∫ q in cylinderRadialSlab c e,
      ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ^ 2 ∂cylinderMeasure ∂cylinderMeasure) ≤
      (b - a) * (e - c) * (cylinderMovingGaussianConstant W t * Real.exp (-d ^ 2 / (16 * t))) ^ 2 := by
  let C := cylinderMovingGaussianConstant W t * Real.exp (-d ^ 2 / (16 * t))
  have hC : 0 ≤ C := mul_nonneg (cylinderMovingGaussianConstant_nonneg W ht) (Real.exp_pos _).le
  have hi := cylinderHeatKernelSeries_separated_square_integrable ℓ hℓ ht hW hd hgap hA hB
  rw [← integral_prod _ hi]
  calc
    _ ≤ ∫ _ : CylinderCoordinates × CylinderCoordinates, C ^ 2
        ∂(cylinderMeasure.restrict (cylinderRadialSlab a b)).prod (cylinderMeasure.restrict (cylinderRadialSlab c e)) := by
      apply integral_mono_ae hi (integrable_const _)
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le
        ((cylinderHeatKernelSeries_measurable ℓ hℓ ht).norm.pow_const 2) measurable_const)).mpr
      filter_upwards [ae_restrict_mem (cylinderRadialSlab_measurable a b)] with p hp
      filter_upwards [ae_restrict_mem (cylinderRadialSlab_measurable c e)] with q hq
      apply (sq_le_sq₀ (norm_nonneg _) hC).mpr
      apply cylinderHeatKernelSeries_separated_gaussian ℓ hℓ ht hW hd p q (hA _ hp.1) (hB _ hq.1)
      have hs : d ≤ q.1 - p.1 := by linarith [hp.1.2,hq.1.1]
      exact hs.trans (le_abs_self _)
    _ = _ := by
      rw [integral_const,measureReal_def,← univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul]
      simp only [Measure.restrict_apply_univ,cylinderRadialSlab_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
        ENNReal.toReal_ofReal (sub_nonneg.mpr hce),smul_eq_mul,C]

end ArithCoh.Jorgenson.Degeneration.Spin
