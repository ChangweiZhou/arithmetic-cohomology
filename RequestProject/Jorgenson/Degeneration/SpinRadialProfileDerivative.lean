module
public import RequestProject.Jorgenson.Degeneration.SpinRadialProfileLinearity
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Operator-norm differentiation from actual integrable convolution profiles -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialProfileOperator_hasDerivAt (p : ℝ → ℝ → ℂ) (q : ℝ → ℂ)
    (hc : ∀ s, Continuous (p s)) (hi : ∀ s, Integrable (p s))
    (hqc : Continuous q) (hqi : Integrable q) (t : ℝ) (B : ℝ → ℝ)
    (hB : Integrable B)
    (hbound : ∀ᶠ s in 𝓝[≠] t, ∀ᵐ r ∂volume,
      ‖(s - t)⁻¹ • (p s r - p t r) - q r‖ ≤ B r)
    (hderiv : ∀ᵐ r ∂volume, HasDerivAt (fun s => p s r) (q r) t) :
    HasDerivAt (fun s => radialProfileOperator (p s) (hc s) (hi s))
      (radialProfileOperator q hqc hqi) t := by
  let E : ℝ → ℝ → ℂ := fun s r => (s - t)⁻¹ • (p s r - p t r) - q r
  have hEc (s : ℝ) : Continuous (E s) := ((hc s).sub (hc t)).const_smul ((s - t)⁻¹ : ℝ) |>.sub hqc
  have hEi (s : ℝ) : Integrable (E s) := (((hi s).sub (hi t)).smul ((s - t)⁻¹ : ℝ)).sub hqi
  have hlim : Tendsto (fun s => ∫ r, ‖E s r‖) (𝓝[≠] t) (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence B
      (F := fun s r => ‖E s r‖) (f := fun _ : ℝ => (0 : ℝ))
      (Eventually.of_forall fun s => (hEc s).norm.aestronglyMeasurable)
      (hbound.mono fun s hs => hs.mono fun r hr => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hr)
      hB (hderiv.mono fun r hr => by
        simpa only [sub_self, norm_zero] using (hr.tendsto_slope.sub_const (q r)).norm)
    simpa only [integral_zero] using hh
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he (s : ℝ) :
      (s - t)⁻¹ • (radialProfileOperator (p s) (hc s) (hi s) -
        radialProfileOperator (p t) (hc t) (hi t)) - radialProfileOperator q hqc hqi =
      radialProfileOperator (E s) (hEc s) (hEi s) := by
    have hcast (a : ℝ) : (RCLike.ofReal a : ℂ) = Complex.ofReal a := rfl
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), hcast,
      ← radialProfileOperator_sub, ← radialProfileOperator_smul, ← radialProfileOperator_sub]
    rfl
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun s => by simpa only [slope, vsub_eq_sub, he] using radialProfileOperator_norm_le (E s) (hEc s) (hEi s)) hlim

end ArithCoh.Jorgenson.Degeneration.Spin
