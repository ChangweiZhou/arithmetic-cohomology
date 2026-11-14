module
public import RequestProject.Jorgenson.Degeneration.SpinRadialProfileDerivative
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianParameterDerivative
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianJetL1

/-! # Operator-norm derivatives of actual polynomial Gaussian convolution -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialPolynomialGaussian_continuous (b x : ℝ) (n : ℕ) :
    Continuous (radialPolynomialGaussian b x n) := by
  unfold radialPolynomialGaussian
  split_ifs <;> fun_prop

theorem radialPolynomialGaussian_class_integrable (b x : ℝ) (n : ℕ) :
    Integrable (radialPolynomialGaussian b x n) := by
  unfold radialPolynomialGaussian
  by_cases hb : 0 < b
  · simpa only [if_pos hb] using (radialPolynomialGaussian_integrable b x hb n).ofReal
  · simp only [if_neg hb]
    exact integrable_zero _ _ _

def radialPolynomialGaussianOperator (b x : ℝ) (n : ℕ) : RadialL2 →L[ℂ] RadialL2 :=
  radialProfileOperator (radialPolynomialGaussian b x n)
    (radialPolynomialGaussian_continuous b x n) (radialPolynomialGaussian_class_integrable b x n)

theorem radialPolynomialGaussianOperator_hasDerivAt {b : ℝ} (hb : 0 < b) (x : ℝ) (n : ℕ) :
    HasDerivAt (fun c => radialPolynomialGaussianOperator c x n)
      (-radialPolynomialGaussianOperator b x (n + 2)) b := by
  let a := b / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a]; linarith
  let B : ℝ → ℝ := fun r => |(r - x) ^ (n + 2)| * Real.exp (-a * (r - x) ^ 2)
  have hB : Integrable B := by
    simpa only [B, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using
      (radialPolynomialGaussian_integrable a x ha (n + 2)).norm
  have hqc : Continuous (fun r => -radialPolynomialGaussian b x (n + 2) r) :=
    (radialPolynomialGaussian_continuous b x (n + 2)).neg
  have hqi : Integrable (fun r => -radialPolynomialGaussian b x (n + 2) r) :=
    (radialPolynomialGaussian_class_integrable b x (n + 2)).neg
  have hderiv := radialProfileOperator_hasDerivAt
    (fun c => radialPolynomialGaussian c x n) (fun r => -radialPolynomialGaussian b x (n + 2) r)
    (fun c => radialPolynomialGaussian_continuous c x n)
    (fun c => radialPolynomialGaussian_class_integrable c x n) hqc hqi b
    (fun r => 2 * B r) (hB.const_mul 2)
  have hd : HasDerivAt (fun c => radialPolynomialGaussianOperator c x n)
      (radialProfileOperator (fun r => -radialPolynomialGaussian b x (n + 2) r) hqc hqi) b := by
    apply hderiv
    · have hn : ∀ᶠ c in 𝓝[≠] b, c ≠ b := by
        filter_upwards [self_mem_nhdsWithin] with c hc
        exact hc
      filter_upwards [(lt_mem_nhds hab).filter_mono nhdsWithin_le_nhds, hn] with c hc hcb
      exact Eventually.of_forall fun r => by
        have hp (s : ℝ) (hs : s ∈ Ioi a) :=
          (radialPolynomialGaussian_parameter_hasDerivAt (ha.trans hs) x n r).hasDerivWithinAt (s := Ioi a)
        have hm (s : ℝ) (hs : s ∈ Ioi a) :
            ‖-radialPolynomialGaussian s x (n + 2) r‖ ≤ B r := by
          rw [norm_neg]
          exact radialPolynomialGaussian_norm_bound ha hs.le x (n + 2) r
        have hLip := (convex_Ioi a).norm_image_sub_le_of_norm_hasDerivWithin_le hp hm hab hc
        have hslope : ‖(c - b)⁻¹ •
            (radialPolynomialGaussian c x n r - radialPolynomialGaussian b x n r)‖ ≤ B r := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          calc
            _ ≤ |c - b|⁻¹ * (B r * ‖c - b‖) := mul_le_mul_of_nonneg_left hLip (inv_nonneg.mpr (abs_nonneg _))
            _ = B r := by rw [Real.norm_eq_abs]; field_simp [sub_ne_zero.mpr hcb]
        have hgB := hm b hab
        have he : ‖(c - b)⁻¹ • (radialPolynomialGaussian c x n r - radialPolynomialGaussian b x n r) -
            -radialPolynomialGaussian b x (n + 2) r‖ ≤ 2 * B r :=
          (norm_sub_le _ _).trans (by linarith)
        exact he
    · exact Eventually.of_forall (radialPolynomialGaussian_parameter_hasDerivAt hb x n)
  have hn : radialProfileOperator (fun r => -radialPolynomialGaussian b x (n + 2) r) hqc hqi =
      -radialPolynomialGaussianOperator b x (n + 2) := by
    simpa only [neg_one_mul, neg_one_smul] using
      radialProfileOperator_smul (radialPolynomialGaussian b x (n + 2))
        (radialPolynomialGaussian_continuous b x (n + 2))
        (radialPolynomialGaussian_class_integrable b x (n + 2)) (-1)
  rw [hn] at hd
  exact hd

end ArithCoh.Jorgenson.Degeneration.Spin
