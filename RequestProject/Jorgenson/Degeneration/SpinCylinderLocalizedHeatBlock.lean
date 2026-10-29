module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderIndicatorProjection
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSeparatedSquareIntegral

/-! The actual original spin heat localized in BOTH source and receiver, with
its literal kernel and produced separated-strip joint square integrability. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

local instance cylinderBlockSigmaFinite : SigmaFinite cylinderMeasure := by
  unfold cylinderMeasure
  infer_instance

def cylinderLocalizedHeatBlock (ℓ : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ)
    (A : Set CylinderCoordinates) (hA : MeasurableSet A) (B : Set CylinderCoordinates) (hB : MeasurableSet B) :
    CylinderL2 →L[ℂ] CylinderL2 :=
  (cylinderIndicatorProjection A hA).comp
    ((cylinderHeatPositiveTime ℓ hℓ t).comp (cylinderIndicatorProjection B hB))

def cylinderLocalizedHeatKernel (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    (A B : Set CylinderCoordinates) (p q : CylinderCoordinates) : ℂ :=
  (A ×ˢ B).indicator (Function.uncurry (cylinderHeatKernelSeries ℓ hℓ ht)) (p,q)

theorem cylinderLocalizedHeatKernel_measurable (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    {A B : Set CylinderCoordinates} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable (Function.uncurry (cylinderLocalizedHeatKernel ℓ hℓ ht A B)) :=
  (cylinderHeatKernelSeries_measurable ℓ hℓ ht).indicator (hA.prod hB)

theorem cylinderLocalizedHeatBlock_ae (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    (A : Set CylinderCoordinates) (hA : MeasurableSet A) (B : Set CylinderCoordinates) (hB : MeasurableSet B)
    (u : CylinderL2) :
    (cylinderLocalizedHeatBlock ℓ hℓ t A hA B hB u : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure]
      fun p => ∫ q, cylinderLocalizedHeatKernel ℓ hℓ ht A B p q * u q ∂cylinderMeasure := by
  filter_upwards [cylinderIndicatorProjection_ae A hA
      (cylinderHeatPositiveTime ℓ hℓ t (cylinderIndicatorProjection B hB u)),
    cylinderHeat_original_kernel ℓ hℓ ht (cylinderIndicatorProjection B hB u)] with p hp hk
  change cylinderIndicatorProjection A hA (cylinderHeatPositiveTime ℓ hℓ t (cylinderIndicatorProjection B hB u)) p = _
  rw [hp]
  by_cases ha : p ∈ A
  · rw [indicator_of_mem ha,hk]
    apply integral_congr_ae
    filter_upwards [cylinderIndicatorProjection_ae B hB u] with q hq
    rw [hq]
    by_cases hb : q ∈ B
    · simp only [indicator_of_mem hb,cylinderLocalizedHeatKernel,indicator_of_mem (show (p,q) ∈ A ×ˢ B from ⟨ha,hb⟩),Function.uncurry_apply_pair]
    · simp only [indicator_of_notMem hb,mul_zero,cylinderLocalizedHeatKernel,
        indicator_of_notMem (show (p,q) ∉ A ×ˢ B from fun h => hb h.2),zero_mul]
  · rw [indicator_of_notMem ha]
    have hz (q : CylinderCoordinates) : cylinderLocalizedHeatKernel ℓ hℓ ht A B p q = 0 :=
      indicator_of_notMem (fun h => ha h.1) _
    simp_rw [hz,zero_mul,integral_zero]

theorem cylinderLocalizedHeatKernel_separated_memLp (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W d a b c e : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d)
    (hgap : b + d ≤ c)
    (hA : ∀ r ∈ Icc a b, |Cylinder.warp ℓ r| ≤ W) (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W) :
    MemLp (Function.uncurry (cylinderLocalizedHeatKernel ℓ hℓ ht (cylinderRadialSlab a b) (cylinderRadialSlab c e))) 2
      (cylinderMeasure.prod cylinderMeasure) := by
  have hi := cylinderHeatKernelSeries_separated_square_integrable ℓ hℓ ht hW hd hgap hA hB
  have hr : MemLp (Function.uncurry (cylinderHeatKernelSeries ℓ hℓ ht)) 2
      ((cylinderMeasure.restrict (cylinderRadialSlab a b)).prod (cylinderMeasure.restrict (cylinderRadialSlab c e))) :=
    (memLp_two_iff_integrable_sq_norm (cylinderHeatKernelSeries_measurable ℓ hℓ ht).aestronglyMeasurable).mpr hi
  rw [Measure.prod_restrict] at hr
  exact (memLp_indicator_iff_restrict ((cylinderRadialSlab_measurable a b).prod (cylinderRadialSlab_measurable c e))).mpr hr

end ArithCoh.Jorgenson.Degeneration.Spin
