module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianParameter
public import RequestProject.Jorgenson.Degeneration.SpinRadialL2Derivative
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Strong L² derivatives of the actual polynomial Gaussian columns -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialPolynomialGaussian_parameter_hasDerivAt {b : ℝ} (hb : 0 < b)
    (x : ℝ) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun c => radialPolynomialGaussian c x n r)
      (-radialPolynomialGaussian b x (n + 2) r) b := by
  have hh := (((hasDerivAt_id b).neg.mul_const ((r - x) ^ 2)).exp.const_mul
    ((r - x) ^ n)).ofReal_comp
  have he : (fun c => radialPolynomialGaussian c x n r) =ᶠ[𝓝 b]
      (fun c => ((((r - x) ^ n * Real.exp (-c * (r - x) ^ 2)) : ℝ) : ℂ)) := by
    filter_upwards [lt_mem_nhds hb] with c hc
    simp only [radialPolynomialGaussian, if_pos hc]
  apply (HasDerivAt.congr_of_eventuallyEq _ he)
  convert hh using 1
  simp only [radialPolynomialGaussian, if_pos hb, Pi.neg_apply, id_eq, Complex.ofReal_one, pow_add, pow_two,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  ring

theorem radialPolynomialGaussianL2_hasDerivAt {b : ℝ} (hb : 0 < b) (x : ℝ) (n : ℕ) :
    HasDerivAt (fun c => radialPolynomialGaussianL2 c x n)
      (-radialPolynomialGaussianL2 b x (n + 2)) b := by
  let a := b / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a]; linarith
  let B : ℝ → ℝ := fun r => |(r - x) ^ (n + 2)| * Real.exp (-a * (r - x) ^ 2)
  have hB : MemLp B 2 volume := by
    simpa only [B, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using
      (radialPolynomialGaussian_memLp a x ha (n + 2)).norm
  have hg : MemLp (fun r => -radialPolynomialGaussian b x (n + 2) r) 2 volume :=
    (radialPolynomialGaussian_class_memLp b x (n + 2)).neg
  have hi : Integrable (fun r => (2 * B r) ^ 2) volume := by
    have hh := hB.const_smul (2 : ℝ)
    exact (memLp_two_iff_integrable_sq hh.1).mp hh
  have hderiv := radialL2_hasDerivAt_of_dominated_slope
    (fun c => radialPolynomialGaussian c x n) (fun r => -radialPolynomialGaussian b x (n + 2) r)
    (fun c => radialPolynomialGaussian_class_memLp c x n) hg b
    (fun r => (2 * B r) ^ 2) hi
  have hd : HasDerivAt (fun c => radialPolynomialGaussianL2 c x n)
      (hg.toLp (fun r => -radialPolynomialGaussian b x (n + 2) r)) b := by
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
        exact (sq_le_sq₀ (norm_nonneg _) (by dsimp [B]; positivity)).mpr he
    · exact Eventually.of_forall (radialPolynomialGaussian_parameter_hasDerivAt hb x n)
  convert hd using 1

end ArithCoh.Jorgenson.Degeneration.Spin
