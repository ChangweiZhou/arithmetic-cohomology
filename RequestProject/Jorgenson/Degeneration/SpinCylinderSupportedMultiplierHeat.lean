module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderRadialMultiplier
public import RequestProject.Jorgenson.Degeneration.SpinCylinderLocalizedPositiveTrace

/-! Literal supported radial multipliers inherit the original separated heat square bound. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderRadialBoundedMultiplier_supported (φ : BoundedContinuousFunction ℝ ℂ)
    {a b : ℝ} (hφ : ∀ r, r ∉ Icc a b → φ r = 0) (u : CylinderL2) :
    cylinderRadialBoundedMultiplier φ
      (cylinderIndicatorProjection (cylinderRadialSlab a b) (cylinderRadialSlab_measurable a b) u) =
      cylinderRadialBoundedMultiplier φ u := by
  apply Lp.ext
  filter_upwards [cylinderRadialBoundedMultiplier_ae φ
      (cylinderIndicatorProjection (cylinderRadialSlab a b) (cylinderRadialSlab_measurable a b) u),
    cylinderRadialBoundedMultiplier_ae φ u,
    cylinderIndicatorProjection_ae (cylinderRadialSlab a b) (cylinderRadialSlab_measurable a b) u] with p h1 h2 h3
  rw [h1,h2,h3]
  by_cases hp : p.1 ∈ Icc a b
  · rw [indicator_of_mem (show p ∈ cylinderRadialSlab a b from ⟨hp,mem_univ _⟩)]
  · rw [hφ p.1 hp,zero_mul,zero_mul]

theorem cylinderSupportedHeat_basis_square (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W d a b c e : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d)
    (hab : a ≤ b) (hce : c ≤ e) (hgap : b + d ≤ c)
    (hA : ∀ r ∈ Icc a b, |Cylinder.warp ℓ r| ≤ W)
    (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W)
    (φ : BoundedContinuousFunction ℝ ℂ) (hφ : ∀ r, r ∉ Icc a b → φ r = 0)
    {ι : Type*} (v : HilbertBasis ι ℂ CylinderL2) :
    Summable (fun i => ‖cylinderRadialBoundedMultiplier φ
      (cylinderHeatPositiveTime ℓ hℓ t (cylinderIndicatorProjection (cylinderRadialSlab c e)
        (cylinderRadialSlab_measurable c e) (v i)))‖ ^ 2) ∧
    (∑' i, ‖cylinderRadialBoundedMultiplier φ
      (cylinderHeatPositiveTime ℓ hℓ t (cylinderIndicatorProjection (cylinderRadialSlab c e)
        (cylinderRadialSlab_measurable c e) (v i)))‖ ^ 2) ≤
      ‖φ‖ ^ 2 * ((b - a) * (e - c) *
        (cylinderMovingGaussianConstant W t * Real.exp (-d ^ 2 / (16 * t))) ^ 2) := by
  let T := cylinderLocalizedHeatBlock ℓ hℓ t (cylinderRadialSlab a b) (cylinderRadialSlab_measurable a b)
    (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e)
  have ht := cylinderSeparatedHeatBlock_square_arbitrary_basis ℓ hℓ ht hW hd hgap hA hB v
  have hs := ArithCoh.Archimedean.summable_norm_sq_continuousLinearMap_apply
    (cylinderRadialBoundedMultiplier φ) (fun i => T (v i)) ht.1
  have he (i : ι) : cylinderRadialBoundedMultiplier φ (T (v i)) =
      cylinderRadialBoundedMultiplier φ
        (cylinderHeatPositiveTime ℓ hℓ t (cylinderIndicatorProjection (cylinderRadialSlab c e)
          (cylinderRadialSlab_measurable c e) (v i))) :=
    cylinderRadialBoundedMultiplier_supported φ hφ _
  simp only [he] at hs
  refine ⟨hs.1,hs.2.trans ?_⟩
  have hb := physicalCylinderHeatKernel_separated_square_integral_bound ℓ hℓ ‹0 < t› hW hd hab hce hgap hA hB
  have hop : ‖cylinderRadialBoundedMultiplier φ‖ ^ 2 ≤ ‖φ‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (cylinderRadialBoundedMultiplier_opNorm_le φ) 2
  apply mul_le_mul hop _ (tsum_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)
  exact ht.2.trans_le hb

end ArithCoh.Jorgenson.Degeneration.Spin
