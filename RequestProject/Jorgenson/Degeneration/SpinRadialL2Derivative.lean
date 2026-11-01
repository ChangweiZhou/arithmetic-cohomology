module
public import RequestProject.Jorgenson.Degeneration.SpinRadialL2Filter
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Differentiating actual L² classes by dominated literal slopes -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- A dominated pointwise difference quotient gives a derivative of the actual
Hilbert classes. The bound is on literal functions, not an assumed L² derivative. -/
theorem radialL2_hasDerivAt_of_dominated_slope (f : ℝ → ℝ → ℂ) (g : ℝ → ℂ)
    (hf : ∀ s, MemLp (f s) 2 volume) (hg : MemLp g 2 volume) (t : ℝ)
    (B : ℝ → ℝ) (hB : Integrable B volume)
    (hbound : ∀ᶠ s in 𝓝[≠] t, ∀ᵐ r ∂volume,
      ‖(s - t)⁻¹ • (f s r - f t r) - g r‖ ^ 2 ≤ B r)
    (hderiv : ∀ᵐ r ∂volume, HasDerivAt (fun s => f s r) (g r) t) :
    HasDerivAt (fun s => (hf s).toLp (f s)) (hg.toLp g) t := by
  let q : ℝ → ℝ → ℂ := fun s r => (s - t)⁻¹ • (f s r - f t r)
  have hq (s : ℝ) : MemLp (q s) 2 volume := ((hf s).sub (hf t)).const_smul ((s - t)⁻¹ : ℝ)
  have hl := radialL2_filter_tendsto_of_dominated q g hq hg B hB hbound
    (hderiv.mono fun r hr => hr.tendsto_slope)
  apply hasDerivAt_iff_tendsto_slope.mpr
  convert hl using 1

end ArithCoh.Jorgenson.Degeneration.Spin
