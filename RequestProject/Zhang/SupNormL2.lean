import RequestProject.Analysis.PlanarElliptic.C0Estimate
import Mathlib.Analysis.Complex.MeanValue

/-!
# Zhang (1992), §3: sup norm versus `L²` norm, polynomially in `n` (local form)

Zhang compares the sup norm and the `L²` norm of sections of `L̄^{⊗ n}` on a
Riemann surface `X_σ` and needs the ratio to grow at most polynomially (in
particular subexponentially) in `n`. In a holomorphic chart a section of
`L^{⊗ n}` is a holomorphic function `f`, and its pointwise norm is
`|f|² e^{−nφ}` for the local weight `φ` of the metric. We prove the local
estimate behind this:

* `norm_sq_le_ball_average` (sub-mean-value property): for `f` holomorphic
  on `B(x, R)` and `0 < ρ < R`,
  `|f(x)|² ≤ (π ρ²)⁻¹ ∫_{B(x,ρ)} |f|²`
  (Cauchy's mean value `f(x)² = ⨍_{|z−x|=r} f²`, `Mathlib`'s
  `DiffContOnCl.circleAverage`, integrated in polar coordinates with the
  planar disc formula `setIntegral_ball_polar` of
  RequestProject/Analysis/PlanarElliptic/C0Estimate.lean);
* **`weighted_sup_le_L2`** (the Bernstein–Markov type bound): if `φ` is
  `L`-Lipschitz on `B(x, 1/n)` and `f` is holomorphic on a larger disc, then

    `|f(x)|² e^{−nφ(x)} ≤ (n²/π) e^{L} ∫_{B(x, 1/n)} |f|² e^{−nφ}`.

  The constant is polynomial in `n`. Covering `X_σ` by finitely many charts
  in which the area density is comparable to Lebesgue measure and the local
  weights are Lipschitz gives `‖s‖_sup² ≤ C n² ‖s‖_{L²}²` for sections of
  `L̄^{⊗ n}` on `X_σ`; that globalization needs tensor powers of the
  complex-fibre line bundles with their metrics, which the branch does not
  have, and is not done here.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Real
open ArithCoh.PlanarElliptic

namespace ArithCoh.Zhang

/-- `‖⨍ g‖ ≤ ⨍ ‖g‖` on a circle. -/
theorem norm_circleAverage_le (g : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    ‖circleAverage g c r‖ ≤ circleAverage (fun z => ‖g z‖) c r := by
  rw [circleAverage_def, circleAverage_def, norm_smul, smul_eq_mul]
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  rw [Real.norm_of_nonneg (inv_nonneg.mpr h2π)]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm h2π) (inv_nonneg.mpr h2π)

/-- On a circle of radius `r` inside the disc of holomorphy,
`2π |f(x)|² ≤ ∫_{−π}^{π} |f(x + r e^{iθ})|² dθ`. -/
theorem norm_sq_le_circle_integral (f : ℂ → ℂ) (hfc : Continuous f) (x : ℂ) {R r : ℝ}
    (hf : DifferentiableOn ℂ f (ball x R)) (hr0 : 0 < r) (hrR : r < R) :
    2 * π * ‖f x‖ ^ 2 ≤ ∫ θ in (-π)..π, ‖f (circleMap x r θ)‖ ^ 2 := by
  have hdc : DiffContOnCl ℂ (fun z => f z ^ 2) (ball x |r|) := by
    rw [abs_of_pos hr0]
    refine ⟨(hf.mono (ball_subset_ball hrR.le)).pow 2, ?_⟩
    exact (hfc.pow 2).continuousOn
  have hmean := hdc.circleAverage
  have h1 : ‖f x‖ ^ 2 ≤ circleAverage (fun z => ‖f z‖ ^ 2) x r := by
    have := norm_circleAverage_le (fun z => f z ^ 2) x r
    rw [hmean] at this
    simpa [norm_pow] using this
  have h2 := integral_circleMap_neg_pi_pi (H := fun z => ‖f z‖ ^ 2) x r
  rw [h2]
  nlinarith [pi_pos]

/-- **Sub-mean-value property of `|f|²`.** For `f` holomorphic on `B(x, R)`
(and continuous on `ℂ`) and `0 < ρ < R`:
`π ρ² |f(x)|² ≤ ∫_{B(x,ρ)} |f|²`. -/
theorem norm_sq_le_ball_average (f : ℂ → ℂ) (hfc : Continuous f) (x : ℂ) {R ρ : ℝ}
    (hf : DifferentiableOn ℂ f (ball x R)) (hρ : 0 < ρ) (hρR : ρ < R) :
    π * ρ ^ 2 * ‖f x‖ ^ 2 ≤ ∫ z in ball x ρ, ‖f z‖ ^ 2 := by
  have hF : Continuous fun s : ℂ => ‖f (x + s)‖ ^ 2 :=
    ((hfc.comp (continuous_const.add continuous_id)).norm).pow 2
  have hpol := setIntegral_ball_polar hF hρ.le
  rw [setIntegral_ball_translate (fun y => ‖f y‖ ^ 2) x ρ] at hpol
  rw [hpol]
  have hcm : ∀ r θ, x + circleMap 0 r θ = circleMap x r θ := fun r θ => by simp [circleMap]
  simp only [hcm]
  have hlow : ∫ r in (0)..ρ, r * (2 * π * ‖f x‖ ^ 2) = π * ρ ^ 2 * ‖f x‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    ring
  rw [← hlow]
  have hcont : Continuous fun r : ℝ => r * ∫ θ in (-π)..π, ‖f (circleMap x r θ)‖ ^ 2 := by
    refine continuous_id.mul ?_
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hc : Continuous fun p : ℝ × ℝ => circleMap x p.1 p.2 :=
      ((continuous_const (y := x)).add continuous_circleMap_zero_prod).congr fun p => hcm p.1 p.2
    exact ((hfc.comp hc).norm).pow 2
  refine intervalIntegral.integral_mono_on hρ.le
    ((continuous_id.mul continuous_const).intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _) fun r hr => ?_
  rcases hr.1.lt_or_eq with hr0 | hr0
  · exact mul_le_mul_of_nonneg_left
      (norm_sq_le_circle_integral f hfc x hf hr0 (lt_of_le_of_lt hr.2 hρR)) hr.1
  · subst hr0; simp

/-- **Sup norm versus `L²` norm in a chart, polynomially in `n`.**
Let `f` be holomorphic on `B(x, R)` with `R > 1/n` (a section of `L^{⊗ n}`
in a holomorphic frame) and let the weight `φ` (`‖frame‖² = e^{−φ}`) satisfy
`|φ(z) − φ(x)| ≤ L |z − x|` on `B(x, 1/n)`. Then
`|f(x)|² e^{−nφ(x)} ≤ (n²/π) e^{L} ∫_{B(x,1/n)} |f|² e^{−nφ}`. -/
theorem weighted_sup_le_L2 (f : ℂ → ℂ) (hfc : Continuous f) (φ : ℂ → ℝ) (hφc : Continuous φ)
    (x : ℂ) {R L : ℝ} (n : ℕ) (hn : 0 < n) (hf : DifferentiableOn ℂ f (ball x R))
    (hR : (n : ℝ)⁻¹ < R) (hL0 : 0 ≤ L)
    (hL : ∀ z ∈ ball x (n : ℝ)⁻¹, |φ z - φ x| ≤ L * ‖z - x‖) :
    ‖f x‖ ^ 2 * exp (-(n * φ x)) ≤
      ((n : ℝ) ^ 2 / π) * exp L * ∫ z in ball x (n : ℝ)⁻¹, ‖f z‖ ^ 2 * exp (-(n * φ z)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set ρ : ℝ := (n : ℝ)⁻¹ with hρ
  have hρ0 : 0 < ρ := inv_pos.mpr hnR
  have hmv := norm_sq_le_ball_average f hfc x hf hρ0 hR
  -- on the small disc, `e^{−nφ(x)} ≤ e^{L} e^{−nφ(z)}`
  have hweight : ∀ z ∈ ball x ρ, exp (-(n * φ x)) ≤ exp L * exp (-(n * φ z)) := by
    intro z hz
    rw [← exp_add]
    apply exp_le_exp.mpr
    have h1 := hL z hz
    have h2 : ‖z - x‖ < ρ := by rw [← dist_eq_norm]; exact hz
    have h3 : (n : ℝ) * ‖z - x‖ ≤ 1 := by
      have := mul_lt_mul_of_pos_left h2 hnR
      rw [hρ, mul_inv_cancel₀ hnR.ne'] at this
      exact this.le
    have h4 : φ z - φ x ≤ L * ‖z - x‖ := (le_abs_self _).trans h1
    have h5 : (n : ℝ) * (φ z - φ x) ≤ L := by
      calc (n : ℝ) * (φ z - φ x) ≤ n * (L * ‖z - x‖) := mul_le_mul_of_nonneg_left h4 hnR.le
        _ = L * (n * ‖z - x‖) := by ring
        _ ≤ L * 1 := mul_le_mul_of_nonneg_left h3 hL0
        _ = L := mul_one L
    nlinarith
  have hcont1 : Continuous fun z => ‖f z‖ ^ 2 := (hfc.norm).pow 2
  have hcont2 : Continuous fun z => ‖f z‖ ^ 2 * exp (-(n * φ z)) :=
    hcont1.mul ((continuous_const.mul hφc).neg.rexp)
  have hint : ∀ {g : ℂ → ℝ}, Continuous g → IntegrableOn g (ball x ρ) :=
    fun hg => (hg.continuousOn.integrableOn_compact (isCompact_closedBall x ρ)).mono_set
      ball_subset_closedBall
  have hπρ : 0 < π * ρ ^ 2 := by positivity
  have hmono : ∫ z in ball x ρ, ‖f z‖ ^ 2 * exp (-(n * φ x)) ≤
      ∫ z in ball x ρ, exp L * (‖f z‖ ^ 2 * exp (-(n * φ z))) := by
    refine setIntegral_mono_on (hint (hcont1.mul continuous_const))
      (hint (continuous_const.mul hcont2)) measurableSet_ball fun z hz => ?_
    have := hweight z hz
    have h0 : 0 ≤ ‖f z‖ ^ 2 := by positivity
    nlinarith
  rw [integral_mul_const, integral_const_mul] at hmono
  have hcoef : (n : ℝ) ^ 2 / π = (π * ρ ^ 2)⁻¹ := by
    rw [hρ]; field_simp
  rw [hcoef]
  have hexp : 0 < exp (-(n * φ x)) := exp_pos _
  calc ‖f x‖ ^ 2 * exp (-(n * φ x))
      = (π * ρ ^ 2)⁻¹ * ((π * ρ ^ 2 * ‖f x‖ ^ 2) * exp (-(n * φ x))) := by
        field_simp
    _ ≤ (π * ρ ^ 2)⁻¹ * ((∫ z in ball x ρ, ‖f z‖ ^ 2) * exp (-(n * φ x))) := by
        gcongr
    _ ≤ (π * ρ ^ 2)⁻¹ * (exp L * ∫ z in ball x ρ, ‖f z‖ ^ 2 * exp (-(n * φ z))) := by
        gcongr
    _ = _ := by ring

end ArithCoh.Zhang
