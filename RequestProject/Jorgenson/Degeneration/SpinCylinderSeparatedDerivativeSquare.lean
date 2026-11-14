module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSupportedMultiplierHeat
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSourceLaplacianSquare
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSquareSumCauchy
public import Mathlib.Analysis.Calculus.Deriv.Support

/-! Produced separated-support square estimates for the actual full-cylinder radial heat derivative. -/
@[expose] public noncomputable section
open Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialTest_derivative_supported (φ : RadialTest) {a b : ℝ}
    (hφ : ∀ r, r ∉ Icc a b → φ r = 0) :
    ∀ r, r ∉ Icc a b → testDeriv φ r = 0 := by
  have hs : Function.support (φ : ℝ → ℂ) ⊆ Icc a b := by
    intro r hr
    by_contra hn
    exact hr (hφ r hn)
  have hts : tsupport (φ : ℝ → ℂ) ⊆ Icc a b := closure_minimal hs isClosed_Icc
  have hd := (support_deriv_subset (f := (φ : ℝ → ℂ))).trans hts
  intro r hr
  change deriv φ r = 0
  by_contra hn
  exact hr (hd hn)

theorem cylinderSeparatedDerivative_basis_square (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W d a b c e : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d)
    (hab : a ≤ b) (hce : c ≤ e) (hgap : b + d ≤ c)
    (hA : ∀ r ∈ Icc a b, |Cylinder.warp ℓ r| ≤ W)
    (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W)
    (φ : RadialTest)
    (hφR : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (hφ : ∀ r, r ∉ Icc a b → φ r = 0)
    {ι : Type*} [Countable ι] (v : HilbertBasis ι ℂ CylinderL2) :
    let F := radialTestBoundedContinuous φ
    let G := radialTestBoundedContinuous (testDeriv φ)
    let Q := (b - a) * (e - c) *
      (cylinderMovingGaussianConstant W t * Real.exp (-d ^ 2 / (16 * t))) ^ 2
    let L := (Real.exp (-1) / (t / 2)) ^ 2 * ((e - c) * cylinderMovingGaussianConstant W t)
    Summable (fun i => ‖cylinderRadialBoundedMultiplier F
      (cylinderRadialHeatDerivative ℓ hℓ ht (cylinderIndicatorProjection (cylinderRadialSlab c e)
        (cylinderRadialSlab_measurable c e) (v i)))‖ ^ 2) ∧
    (∑' i, ‖cylinderRadialBoundedMultiplier F
      (cylinderRadialHeatDerivative ℓ hℓ ht (cylinderIndicatorProjection (cylinderRadialSlab c e)
        (cylinderRadialSlab_measurable c e) (v i)))‖ ^ 2) ≤
      2 * Real.sqrt L * Real.sqrt (‖F * F‖ ^ 2 * Q) + ‖F‖ ^ 2 * Q + 4 * ‖G‖ ^ 2 * Q := by
  let F := radialTestBoundedContinuous φ
  let G := radialTestBoundedContinuous (testDeriv φ)
  let P := cylinderIndicatorProjection (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e)
  let M := cylinderRadialBoundedMultiplier F
  let N := cylinderRadialBoundedMultiplier G
  let H := fun i => cylinderHeatPositiveTime ℓ hℓ t (P (v i))
  let LH := fun i => cylinderLaplacianHeat ℓ hℓ t (P (v i))
  let DH := fun i => cylinderRadialHeatDerivative ℓ hℓ ht (P (v i))
  have hLH := cylinderSourceLaplacian_basis_square ℓ hℓ ht hW hce hB v
  have hMH := cylinderSupportedHeat_basis_square ℓ hℓ ht hW hd hab hce hgap hA hB F hφ v
  have hNH := cylinderSupportedHeat_basis_square ℓ hℓ ht hW hd hab hce hgap hA hB G
    (radialTest_derivative_supported φ hφ) v
  have hMMH := cylinderSupportedHeat_basis_square ℓ hℓ ht hW hd hab hce hgap hA hB (F * F)
    (fun r hr => by change φ r * φ r = 0; rw [hφ r hr,zero_mul]) v
  simp only [cylinderRadialBoundedMultiplier_mul] at hMMH
  have hMDH := ArithCoh.Archimedean.summable_norm_sq_continuousLinearMap_apply M DH
    (cylinderSourceRadialDerivative_basis_summable ℓ hℓ ht hW hB v)
  have hcross := cylinderSquareSum_norm_product LH (fun i => M (M (H i))) hLH.1 hMMH.1
  have hn (i : ι) : ‖M (DH i)‖ ^ 2 ≤
      2 * (‖LH i‖ * ‖M (M (H i))‖) + ‖M (H i)‖ ^ 2 + 4 * ‖N (H i)‖ ^ 2 := by
    have hh := cylinderHeat_cutoff_derivative_energy ℓ hℓ ht φ hφR (P (v i))
    rw [← cylinderLaplacianHeat_original ℓ hℓ ht] at hh
    simpa only [mul_assoc] using hh
  have hs := ((hcross.1.hasSum.mul_left 2).add hMH.1.hasSum).add (hNH.1.hasSum.mul_left 4)
  have hb := hMDH.1.tsum_le_tsum hn hs.summable
  rw [hs.tsum_eq] at hb
  have hc := mul_le_mul (Real.sqrt_le_sqrt hLH.2) (Real.sqrt_le_sqrt hMMH.2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨hMDH.1,?_⟩
  change (∑' i, ‖M (DH i)‖ ^ 2) ≤ _
  nlinarith [hcross.2,hMH.2,hNH.2,hc]

end ArithCoh.Jorgenson.Degeneration.Spin
