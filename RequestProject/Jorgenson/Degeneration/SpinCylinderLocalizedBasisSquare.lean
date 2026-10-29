module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderLocalizedHeatBlock
public import RequestProject.Jorgenson.Degeneration.SpinCylinderCountableBasis
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSeparatedPowerIntegral
public import RequestProject.Archimedean.HeatKernelSchurBasisSquareSum

/-! The actual original localized cylinder heat basis-square sum equals the
literal physical heat square integral. Parseval and integration produce the
identity; no Hilbert-Schmidt/trace formula is supplied as an endpoint. -/
@[expose] public noncomputable section
open MeasureTheory Filter Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

local instance cylinderSquareSigmaFinite : SigmaFinite cylinderMeasure := by
  unfold cylinderMeasure
  infer_instance

theorem cylinderLocalizedHeatBlock_basis_hasSum (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (A : Set CylinderCoordinates) (hA : MeasurableSet A)
    (B : Set CylinderCoordinates) (hB : MeasurableSet B)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ CylinderL2)
    (hK : MemLp (Function.uncurry (cylinderLocalizedHeatKernel ℓ hℓ ht A B)) 2 (cylinderMeasure.prod cylinderMeasure)) :
    HasSum (fun i => ‖cylinderLocalizedHeatBlock ℓ hℓ t A hA B hB (b i)‖ ^ 2)
      (∫ z : CylinderCoordinates × CylinderCoordinates, ‖cylinderLocalizedHeatKernel ℓ hℓ ht A B z.1 z.2‖ ^ 2
        ∂cylinderMeasure.prod cylinderMeasure) := by
  let T := cylinderLocalizedHeatBlock ℓ hℓ t A hA B hB
  let K := cylinderLocalizedHeatKernel ℓ hℓ ht A B
  have hm : Measurable (Function.uncurry K) := cylinderLocalizedHeatKernel_measurable ℓ hℓ ht hA hB
  have hsq : Integrable (fun z : CylinderCoordinates × CylinderCoordinates => ‖K z.1 z.2‖^2) (cylinderMeasure.prod cylinderMeasure) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hK
  have hr : ∀ᵐ x ∂cylinderMeasure, MemLp (K x) 2 cylinderMeasure := by
    filter_upwards [hsq.prod_right_ae] with x hx
    have hm : Measurable (K x) :=
      hm.comp (show Measurable (fun y : CylinderCoordinates => (x,y)) from by fun_prop)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hx
  have ha : ∀ᵐ x ∂cylinderMeasure, ∀ i : ι,
      T (b i) x = ∫ y, K x y * b i y ∂cylinderMeasure := by
    apply eventually_countable_forall.2
    intro i
    exact cylinderLocalizedHeatBlock_ae ℓ hℓ ht A hA B hB (b i)
  have hp : ∀ᵐ x ∂cylinderMeasure, HasSum (fun i => ‖T (b i) x‖^2)
      (∫ y, ‖K x y‖^2 ∂cylinderMeasure) := by
    filter_upwards [hr,ha] with x hx hax
    simpa only [hax] using complexL2_hasSum_sq_kernel_row b (K x) hx
  have ht : Integrable (fun x => ∑' i, ‖T (b i) x‖^2) cylinderMeasure := by
    apply hsq.integral_prod_left.congr
    filter_upwards [hp] with x hx
    exact hx.tsum_eq.symm
  have h := hasSum_integral_of_dominated_convergence
    (fun i x => ‖T (b i) x‖^2)
    (fun i => ((Lp.stronglyMeasurable (T (b i))).measurable.norm.pow_const 2).aestronglyMeasurable)
    (fun i => Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs,abs_sq,le_refl])
    (hp.mono fun x hx => hx.summable) ht hp
  rw [← integral_prod _ hsq] at h
  simpa only [← complexL2_norm_sq_integral] using h

theorem cylinderSeparatedHeatBlock_basis_hasSum (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W d a b c e : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d)
    (hgap : b + d ≤ c)
    (hA : ∀ r ∈ Icc a b, |Cylinder.warp ℓ r| ≤ W) (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W) :
    HasSum (fun i : cylinderHilbertBasisIndex =>
      ‖cylinderLocalizedHeatBlock ℓ hℓ t (cylinderRadialSlab a b) (cylinderRadialSlab_measurable a b)
        (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e) (cylinderHilbertBasis i)‖ ^ 2)
      (∫ p in cylinderRadialSlab a b, ∫ q in cylinderRadialSlab c e,
        ‖physicalCylinderHeatKernel ℓ hℓ ht p q‖ ^ 2 ∂physicalCylinderMeasure ∂physicalCylinderMeasure) := by
  rw [physicalCylinderHeatKernel_square_normalization]
  have hh := cylinderLocalizedHeatBlock_basis_hasSum ℓ hℓ ht
    (cylinderRadialSlab a b) (cylinderRadialSlab_measurable a b)
    (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e) cylinderHilbertBasis
    (cylinderLocalizedHeatKernel_separated_memLp ℓ hℓ ht hW hd hgap hA hB)
  have hi := cylinderHeatKernelSeries_separated_square_integrable ℓ hℓ ht hW hd hgap hA hB
  have he : (fun z : CylinderCoordinates × CylinderCoordinates =>
      ‖cylinderLocalizedHeatKernel ℓ hℓ ht (cylinderRadialSlab a b) (cylinderRadialSlab c e) z.1 z.2‖ ^ 2) =
    (cylinderRadialSlab a b ×ˢ cylinderRadialSlab c e).indicator
      (fun z => ‖cylinderHeatKernelSeries ℓ hℓ ht z.1 z.2‖ ^ 2) := by
    funext z
    by_cases hz : z ∈ cylinderRadialSlab a b ×ˢ cylinderRadialSlab c e
    · simp only [cylinderLocalizedHeatKernel,indicator_of_mem hz]
      rfl
    · simp only [cylinderLocalizedHeatKernel,indicator_of_notMem hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [he,integral_indicator ((cylinderRadialSlab_measurable a b).prod (cylinderRadialSlab_measurable c e)),
    ← Measure.prod_restrict,integral_prod _ hi] at hh
  exact hh

theorem cylinderSeparatedHeatBlock_basis_square_bound (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {W d a b c e : ℝ} (hW : 0 ≤ W) (hd : 0 < d)
    (hab : a ≤ b) (hce : c ≤ e) (hgap : b + d ≤ c)
    (hA : ∀ r ∈ Icc a b, |Cylinder.warp ℓ r| ≤ W) (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W) :
    (∑' i : cylinderHilbertBasisIndex,
      ‖cylinderLocalizedHeatBlock ℓ hℓ t (cylinderRadialSlab a b) (cylinderRadialSlab_measurable a b)
        (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e) (cylinderHilbertBasis i)‖ ^ 2) ≤
      ((b - a) * (e - c) * cylinderSeparatedPowerConstant W d ^ 2) * t ^ 4 := by
  rw [(cylinderSeparatedHeatBlock_basis_hasSum ℓ hℓ ht hW hd.le hgap hA hB).tsum_eq]
  exact physicalCylinderHeatKernel_separated_fourth_power_integral ℓ hℓ ht ht1 hW hd hab hce hgap hA hB

end ArithCoh.Jorgenson.Degeneration.Spin
