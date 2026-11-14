module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderMovingGaussianBound

/-! Explicit polynomial small-time growth of the original moving-collar
Gaussian constants. The cutoff slope is the already constructed fixed bump. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialMovingPointPolynomialConstant : ℝ := 50 + 102 * radialCutoffDerivativeBound ^ 2

theorem radialMovingPointCoefficient_small_time {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    radialMovingPointCoefficient t ≤ radialMovingPointPolynomialConstant / t ^ 3 := by
  let F := Real.exp (-1) / t
  let z := 1 / t
  let D := radialCutoffDerivativeBound ^ 2
  have hD : 0 ≤ D := sq_nonneg _
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hz : 1 ≤ z := (one_le_div ht).mpr ht1
  have hz0 : 0 ≤ z := le_trans zero_le_one hz
  have hFz : F ≤ z := div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by norm_num)) ht.le
  have he : radialMovingPointCoefficient t = 8 * F ^ 3 + (24 + 16 * D) * F ^ 2 +
      (60 * D + 12) * F + 26 * D + 6 := by
    unfold radialMovingPointCoefficient radialMovingPointConstant radialMovingHeatConstant
    dsimp [F,D]
    ring
  have hz12 : z ≤ z ^ 2 := by nlinarith
  have hz23 : z ^ 2 ≤ z ^ 3 := by nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz)]
  have hz13 : z ≤ z ^ 3 := hz12.trans hz23
  have hz03 : 1 ≤ z ^ 3 := hz.trans hz13
  have h2 := mul_le_mul_of_nonneg_left hz23 (by positivity : 0 ≤ 24 + 16 * D)
  have h1 := mul_le_mul_of_nonneg_left hz13 (by positivity : 0 ≤ 60 * D + 12)
  have h0 := mul_le_mul_of_nonneg_left hz03 (by positivity : 0 ≤ 26 * D + 6)
  calc
    _ = _ := he
    _ ≤ 8 * z ^ 3 + (24 + 16 * D) * z ^ 2 + (60 * D + 12) * z + 26 * D + 6 := by gcongr
    _ ≤ (50 + 102 * D) * z ^ 3 := by nlinarith only [h2,h1,h0]
    _ = _ := by dsimp [z,D,radialMovingPointPolynomialConstant]; ring

def radialMovingRieszPolynomialConstant : ℝ := 16 * Real.exp 4 * radialMovingPointPolynomialConstant

theorem radialMovingRieszCoefficient_half_small_time {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    radialMovingRieszCoefficient (t / 2) ≤ radialMovingRieszPolynomialConstant / t ^ 3 := by
  have hh := mul_le_mul_of_nonneg_left
    (radialMovingPointCoefficient_small_time (half_pos ht) (by linarith : t / 2 ≤ 1))
    (by positivity : 0 ≤ 2 * Real.exp 4)
  change radialMovingRieszCoefficient (t / 2) ≤ _ at hh
  apply hh.trans_eq
  unfold radialMovingRieszPolynomialConstant
  ring

theorem radialMovingRieszPolynomialConstant_nonneg : 0 ≤ radialMovingRieszPolynomialConstant := by
  unfold radialMovingRieszPolynomialConstant radialMovingPointPolynomialConstant
  positivity

end ArithCoh.Jorgenson.Degeneration.Spin
