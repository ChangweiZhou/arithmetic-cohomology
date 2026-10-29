module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSourceHeatSquareBound
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatCutoffErrorSquare

/-! Quantitative native derivative heat square bounds, uniform in cylinder length. -/
@[expose] public noncomputable section
open Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinderSourceRadialDerivative_basis_square_bound (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W c e : ℝ} (hW : 0 ≤ W) (hce : c ≤ e)
    (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ CylinderL2) :
    (∑' i, ‖cylinderRadialHeatDerivative ℓ hℓ ht
      (cylinderIndicatorProjection (cylinderRadialSlab c e)
        (cylinderRadialSlab_measurable c e) (b i))‖ ^ 2) ≤
      (Real.exp (-1) / (t / 2) + 1 / 2) * ((e - c) * cylinderMovingGaussianConstant W t) := by
  let P := cylinderIndicatorProjection (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e)
  let A := cylinderRadialHeatDerivative ℓ hℓ (half_pos ht)
  have hs := ArithCoh.Archimedean.summable_norm_sq_continuousLinearMap_apply A
    (fun i => cylinderHeatPositiveTime ℓ hℓ (t / 2) (P (b i)))
    (cylinderSourceHeat_basis_summable ℓ hℓ (half_pos ht) hW hB b)
  have ha : ‖A‖ ^ 2 ≤ Real.exp (-1) / (t / 2) + 1 / 2 := by
    have hh := cylinderRadialHeatDerivative_opNorm ℓ hℓ (half_pos ht)
    have hc : 0 ≤ Real.exp (-1) / (t / 2) + 1 / 2 := by positivity
    exact (pow_le_pow_left₀ (norm_nonneg A) hh 2).trans_eq (Real.sq_sqrt hc)
  have hb := cylinderSourceHeat_basis_square_bound ℓ hℓ (half_pos ht) hW hce hB b
  simp only [add_halves] at hb
  rw [cylinderRadialHeatDerivative_half ℓ hℓ ht]
  change (∑' i, ‖A (cylinderHeatPositiveTime ℓ hℓ (t / 2) (P (b i)))‖ ^ 2) ≤ _
  exact hs.2.trans (mul_le_mul ha hb
    (tsum_nonneg (fun _ => sq_nonneg _)) (by positivity))

end ArithCoh.Jorgenson.Degeneration.Spin
