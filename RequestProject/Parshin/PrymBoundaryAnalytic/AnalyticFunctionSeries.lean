import RequestProject.Parshin.PrymBoundaryAnalytic.InfiniteCollar
import RequestProject.Parshin.PrymBoundaryAnalytic.PolarCoordinates
set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal NNReal
namespace ArithCoh.Parshin.PrymBoundaryAnalytic

/-- The scalar coefficient series sums to the given analytic function,
not just to an independently defined formal-series sum. -/
theorem analyticFunction_hasSum (f : ℂ → ℂ)
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (R : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall f p 0 R) (z : ℂ)
    (hz : z ∈ Metric.eball 0 R) :
    HasSum (fun n : ℕ => p.coeff n * z^n) (f z) := by
  simpa only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul, mul_comm] using hf.hasSum hz

theorem analyticFunction_tsum (f : ℂ → ℂ)
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (R : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall f p 0 R) (z : ℂ)
    (hz : z ∈ Metric.eball 0 R) :
    (∑' n : ℕ, p.coeff n * z^n) = f z :=
  (analyticFunction_hasSum f p R hf z hz).tsum_eq

/-- Removing the constant coefficient gives the actual regular tail of `f`. -/
theorem analyticFunctionTail_hasSum (f : ℂ → ℂ)
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (R : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall f p 0 R) (z : ℂ)
    (hz : z ∈ Metric.eball 0 R) :
    HasSum (fun n : ℕ => analyticTailCoefficients p n * z^(n+1)) (f z-f 0) := by
  have hzero : p.coeff 0 = f 0 := hf.coeff_zero (fun _ => 1)
  have hs : HasSum (fun n : ℕ => p.coeff (n+1) * z^(n+1)) (f z-p.coeff 0) := by
    simpa only [Finset.sum_range_one, pow_zero, mul_one] using
      (hasSum_nat_add_iff' 1).mpr (analyticFunction_hasSum f p R hf z hz)
  rw [hzero] at hs
  exact hs

theorem analyticFunctionTail_tsum (f : ℂ → ℂ)
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (R : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall f p 0 R) (z : ℂ)
    (hz : z ∈ Metric.eball 0 R) :
    (∑' n : ℕ, analyticTailCoefficients p n * z^(n+1)) = f z-f 0 :=
  (analyticFunctionTail_hasSum f p R hf z hz).tsum_eq

/-- Positive Fourier modes are precisely powers of the actual coordinate `u`. -/
theorem positiveCollarTerm_eq_coordinate_power
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (x θ : ℝ) (n : ℕ) :
    positiveCollarTerm (analyticTailCoefficients p) x θ n =
      analyticTailCoefficients p n * polarCoordinate x θ^(n+1) := by
  unfold positiveCollarTerm polarCoordinate angularMode
  rw [← Complex.exp_nat_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Negative modes are powers of the second actual plumbing coordinate `v`. -/
theorem negativeCollarTerm_eq_coordinate_power
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (s x θ : ℝ) (n : ℕ) :
    negativeCollarTerm (analyticTailCoefficients p) s x θ n =
      analyticTailCoefficients p n * polarCoordinate (-s-x) (-θ)^(n+1) := by
  unfold negativeCollarTerm polarCoordinate angularMode
  rw [← Complex.exp_nat_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem positiveAnalyticCollar_tsum (f : ℂ → ℂ)
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (R : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall f p 0 R) (x θ : ℝ)
    (hz : polarCoordinate x θ ∈ Metric.eball 0 R) :
    (∑' n : ℕ, positiveCollarTerm (analyticTailCoefficients p) x θ n) =
      f (polarCoordinate x θ)-f 0 := by
  simp_rw [positiveCollarTerm_eq_coordinate_power]
  exact analyticFunctionTail_tsum f p R hf _ hz

theorem negativeAnalyticCollar_tsum (f : ℂ → ℂ)
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (R : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall f p 0 R) (s x θ : ℝ)
    (hz : polarCoordinate (-s-x) (-θ) ∈ Metric.eball 0 R) :
    (∑' n : ℕ, negativeCollarTerm (analyticTailCoefficients p) s x θ n) =
      f (polarCoordinate (-s-x) (-θ))-f 0 := by
  simp_rw [negativeCollarTerm_eq_coordinate_power]
  exact analyticFunctionTail_tsum f p R hf _ hz

/-- The infinite Laurent function is the sum of the two given analytic tails
and the residue coefficient, once the coordinates lie in their genuine disks. -/
theorem infiniteCollar_eq_analytic_functions (c : ℂ) (f g : ℂ → ℂ)
    (p q : FormalMultilinearSeries ℂ ℂ ℂ) (R S : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall f p 0 R) (hg : HasFPowerSeriesOnBall g q 0 S)
    (s x θ : ℝ)
    (hu : polarCoordinate x θ ∈ Metric.eball 0 R)
    (hv : polarCoordinate (-s-x) (-θ) ∈ Metric.eball 0 S) :
    infiniteCollar c (analyticTailCoefficients p) (analyticTailCoefficients q) s x θ =
      c+(f (polarCoordinate x θ)-f 0)+(g (polarCoordinate (-s-x) (-θ))-g 0) := by
  unfold infiniteCollar
  rw [positiveAnalyticCollar_tsum f p R hf x θ hu,
    negativeAnalyticCollar_tsum g q S hg s x θ hv]

theorem polarCoordinate_norm (x θ : ℝ) : ‖polarCoordinate x θ‖ = Real.exp x := by
  simp [polarCoordinate, Complex.norm_exp]

/-- A disk extending beyond the outer circle contains the whole logarithmic
coordinate half-cylinder. -/
theorem polarCoordinate_mem_eball (x θ : ℝ) (R : ℝ≥0∞)
    (hx : x ≤ 0) (hR : 1 < R) : polarCoordinate x θ ∈ Metric.eball 0 R := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right, polarCoordinate_norm]
  exact lt_of_le_of_lt (by
    simpa using ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr hx)) hR

/-- On the actual plumbing collar, radius greater than one supplies both disk
memberships internally. No function/series identification is assumed. -/
theorem infiniteCollar_eq_analytic_functions_on_collar (c : ℂ) (f g : ℂ → ℂ)
    (p q : FormalMultilinearSeries ℂ ℂ ℂ) (R S : ℝ≥0∞)
    (hf : HasFPowerSeriesOnBall f p 0 R) (hg : HasFPowerSeriesOnBall g q 0 S)
    (hR : 1 < R) (hS : 1 < S) (s x θ : ℝ) (hx : x ∈ Set.Icc (-s) 0) :
    infiniteCollar c (analyticTailCoefficients p) (analyticTailCoefficients q) s x θ =
      c+(f (polarCoordinate x θ)-f 0)+(g (polarCoordinate (-s-x) (-θ))-g 0) := by
  exact infiniteCollar_eq_analytic_functions c f g p q R S hf hg s x θ
    (polarCoordinate_mem_eball x θ R hx.2 hR)
    (polarCoordinate_mem_eball (-s-x) (-θ) S (by linarith [hx.1]) hS)

end ArithCoh.Parshin.PrymBoundaryAnalytic
