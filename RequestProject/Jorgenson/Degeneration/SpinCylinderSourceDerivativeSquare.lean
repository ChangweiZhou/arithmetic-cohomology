module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSourceHeatSquare
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatDerivativeSemigroup
public import RequestProject.Archimedean.HilbertBasisSquareSumComposition

/-! The actual source-localized cylinder heat and its native radial derivative
have finite basis-square sums, with the receiving variable on the entire cylinder. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

local instance cylinderSourceDerivativeSigmaFinite : SigmaFinite cylinderMeasure := by
  unfold cylinderMeasure
  infer_instance

theorem cylinderIndicatorProjection_univ_apply (u : CylinderL2) :
    cylinderIndicatorProjection univ MeasurableSet.univ u = u := by
  apply Lp.ext
  simpa only [indicator_univ] using
    cylinderIndicatorProjection_ae univ MeasurableSet.univ u

theorem cylinderSourceHeat_basis_summable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W c e : ℝ} (hW : 0 ≤ W)
    (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ CylinderL2) :
    Summable (fun i => ‖cylinderHeatPositiveTime ℓ hℓ t
      (cylinderIndicatorProjection (cylinderRadialSlab c e)
        (cylinderRadialSlab_measurable c e) (b i))‖ ^ 2) := by
  have h := (cylinderLocalizedHeatBlock_basis_hasSum ℓ hℓ ht univ MeasurableSet.univ
    (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e) b
    (cylinderLocalizedHeatKernel_source_memLp ℓ hℓ ht hW hB)).summable
  simpa only [cylinderLocalizedHeatBlock,ContinuousLinearMap.comp_apply,
    cylinderIndicatorProjection_univ_apply] using h

theorem cylinderSourceRadialDerivative_basis_summable (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W c e : ℝ} (hW : 0 ≤ W)
    (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ CylinderL2) :
    Summable (fun i => ‖cylinderRadialHeatDerivative ℓ hℓ ht
      (cylinderIndicatorProjection (cylinderRadialSlab c e)
        (cylinderRadialSlab_measurable c e) (b i))‖ ^ 2) := by
  have h := (ArithCoh.Archimedean.summable_norm_sq_continuousLinearMap_apply
    (cylinderRadialHeatDerivative ℓ hℓ (half_pos ht))
    (fun i => cylinderHeatPositiveTime ℓ hℓ (t / 2)
      (cylinderIndicatorProjection (cylinderRadialSlab c e)
        (cylinderRadialSlab_measurable c e) (b i)))
    (cylinderSourceHeat_basis_summable ℓ hℓ (half_pos ht) hW hB b)).1
  simpa only [cylinderRadialHeatDerivative_half ℓ hℓ ht,
    ContinuousLinearMap.comp_apply] using h

end ArithCoh.Jorgenson.Degeneration.Spin
