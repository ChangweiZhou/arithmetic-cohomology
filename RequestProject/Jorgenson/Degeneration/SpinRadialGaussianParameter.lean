module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianL2
public import RequestProject.Jorgenson.Degeneration.SpinRadialL2Filter

/-! # L² continuity of actual polynomial Gaussian columns -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialPolynomialGaussian (b x : ℝ) (n : ℕ) (r : ℝ) : ℂ :=
  if 0 < b then ((r - x) ^ n * Real.exp (-b * (r - x) ^ 2) : ℝ) else 0

theorem radialPolynomialGaussian_class_memLp (b x : ℝ) (n : ℕ) :
    MemLp (radialPolynomialGaussian b x n) 2 volume := by
  unfold radialPolynomialGaussian
  by_cases hb : 0 < b
  · simpa only [radialPolynomialGaussian, if_pos hb] using
      (radialPolynomialGaussian_memLp b x hb n).ofReal (K := ℂ)
  · simp only [if_neg hb]
    exact MemLp.zero

def radialPolynomialGaussianL2 (b x : ℝ) (n : ℕ) : RadialL2 :=
  (radialPolynomialGaussian_class_memLp b x n).toLp (radialPolynomialGaussian b x n)

theorem radialPolynomialGaussian_norm_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (x : ℝ) (n : ℕ) (r : ℝ) :
    ‖radialPolynomialGaussian b x n r‖ ≤ |(r - x) ^ n| * Real.exp (-a * (r - x) ^ 2) := by
  simp only [radialPolynomialGaussian, if_pos (ha.trans_le hab), Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (r - x)]

theorem radialPolynomialGaussianL2_continuousAt {b : ℝ} (hb : 0 < b) (x : ℝ) (n : ℕ) :
    ContinuousAt (fun a => radialPolynomialGaussianL2 a x n) b := by
  let a := b / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let B : ℝ → ℝ := fun r => 2 * |(r - x) ^ n| * Real.exp (-a * (r - x) ^ 2)
  have hB : MemLp B 2 volume := by
    have hh := ((radialPolynomialGaussian_memLp a x ha n).norm).const_smul (2 : ℝ)
    convert hh using 1
    funext r
    simp only [B, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    ring
  apply radialL2_filter_tendsto_of_dominated
    (fun c => radialPolynomialGaussian c x n) (radialPolynomialGaussian b x n)
    (fun c => radialPolynomialGaussian_class_memLp c x n)
    (radialPolynomialGaussian_class_memLp b x n) (fun r => B r ^ 2)
    ((memLp_two_iff_integrable_sq hB.1).mp hB)
  · have hh : ∀ᶠ c in 𝓝 b, a < c := lt_mem_nhds (by change b / 2 < b; linarith)
    filter_upwards [hh] with c hc
    exact Eventually.of_forall fun r => by
      have h1 := radialPolynomialGaussian_norm_bound ha hc.le x n r
      have h2 := radialPolynomialGaussian_norm_bound (b := b) ha (by dsimp [a]; linarith) x n r
      have he : ‖radialPolynomialGaussian c x n r - radialPolynomialGaussian b x n r‖ ≤ B r := by
        calc
          _ ≤ ‖radialPolynomialGaussian c x n r‖ + ‖radialPolynomialGaussian b x n r‖ := norm_sub_le _ _
          _ ≤ B r := by dsimp [B]; linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by dsimp [B]; positivity)).mpr he
  · exact Eventually.of_forall fun r => by
      have hh : ∀ᶠ c in 𝓝 b, 0 < c := lt_mem_nhds hb
      have he : (fun c => radialPolynomialGaussian c x n r) =ᶠ[𝓝 b]
          (fun c => (((r - x) ^ n * Real.exp (-c * (r - x) ^ 2) : ℝ) : ℂ)) := by
        filter_upwards [hh] with c hc
        simp only [radialPolynomialGaussian, if_pos hc]
      apply Tendsto.congr' he.symm
      simpa only [radialPolynomialGaussian, if_pos hb] using
        (show ContinuousAt (fun c : ℝ => (((r - x) ^ n * Real.exp (-c * (r - x) ^ 2) : ℝ) : ℂ)) b by fun_prop).tendsto

end ArithCoh.Jorgenson.Degeneration.Spin
