module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSeparatedDerivativeSquare
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatCutoffErrorSquare

/-! Gaussian separated-source square bound for the actual native heat cutoff commutator. -/
@[expose] public noncomputable section
open Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderSeparatedCutoffError_basis_square (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W d a b c e : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d)
    (hab : a ≤ b) (hce : c ≤ e) (hgap : b + d ≤ c)
    (hA : ∀ r ∈ Icc a b, |Cylinder.warp ℓ r| ≤ W)
    (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W)
    (φ : RadialTest)
    (hφR : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (hφ : ∀ r, r ∉ Icc a b → φ r = 0)
    {ι : Type*} [Countable ι] (v : HilbertBasis ι ℂ CylinderL2) :
    let F := radialTestBoundedContinuous (testDeriv φ)
    let G := radialTestBoundedContinuous (testDeriv (testDeriv φ))
    let Q := (b - a) * (e - c) *
      (cylinderMovingGaussianConstant W t * Real.exp (-d ^ 2 / (16 * t))) ^ 2
    let L := (Real.exp (-1) / (t / 2)) ^ 2 * ((e - c) * cylinderMovingGaussianConstant W t)
    Summable (fun i => ‖cylinderHeatCutoffError ℓ hℓ ht φ
      (cylinderIndicatorProjection (cylinderRadialSlab c e)
        (cylinderRadialSlab_measurable c e) (v i))‖ ^ 2) ∧
    (∑' i, ‖cylinderHeatCutoffError ℓ hℓ ht φ
      (cylinderIndicatorProjection (cylinderRadialSlab c e)
        (cylinderRadialSlab_measurable c e) (v i))‖ ^ 2) ≤
      8 * (2 * Real.sqrt L * Real.sqrt (‖F * F‖ ^ 2 * Q) + ‖F‖ ^ 2 * Q + 4 * ‖G‖ ^ 2 * Q) +
        2 * (‖G‖ ^ 2 * Q) := by
  let P := cylinderIndicatorProjection (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e)
  let x := fun i => cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
    (cylinderRadialHeatDerivative ℓ hℓ ht (P (v i)))
  let y := fun i => cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv (testDeriv φ)))
    (cylinderHeatPositiveTime ℓ hℓ t (P (v i)))
  have hx := cylinderSeparatedDerivative_basis_square ℓ hℓ ht hW hd hab hce hgap hA hB
    (testDeriv φ) (radialTestDerivative_real φ hφR) (radialTest_derivative_supported φ hφ) v
  have hy := cylinderSupportedHeat_basis_square ℓ hℓ ht hW hd hab hce hgap hA hB
    (radialTestBoundedContinuous (testDeriv (testDeriv φ)))
    (radialTest_derivative_supported (testDeriv φ) (radialTest_derivative_supported φ hφ)) v
  have hb (i : ι) : ‖-(x i + x i) - y i‖ ^ 2 ≤ 8 * ‖x i‖ ^ 2 + 2 * ‖y i‖ ^ 2 := by
    have h1 := norm_sub_le (-(x i + x i)) (y i)
    rw [norm_neg] at h1
    have h2 := norm_add_le (x i) (x i)
    have h0 := norm_nonneg (-(x i + x i) - y i)
    nlinarith [sq_nonneg (2 * ‖x i‖ - ‖y i‖)]
  have hs := ((hx.1.hasSum.mul_left 8).add (hy.1.hasSum.mul_left 2))
  have hl := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖-(x i + x i) - y i‖) hb hs.summable
  have htotal := hl.tsum_le_tsum hb hs.summable
  rw [hs.tsum_eq] at htotal
  have hbound := htotal.trans (add_le_add (mul_le_mul_of_nonneg_left hx.2 (by norm_num))
    (mul_le_mul_of_nonneg_left hy.2 (by norm_num)))
  simpa only [cylinderHeatCutoffError,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply] using
    And.intro hl hbound

end ArithCoh.Jorgenson.Degeneration.Spin
