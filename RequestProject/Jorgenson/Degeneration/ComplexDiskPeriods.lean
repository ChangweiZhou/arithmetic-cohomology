module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Exact periods of regular disk differentials on actual closed curves

A primitive is obtained from the library's proved disk primitive theorem.
The real fundamental theorem of calculus then shows the actual parameter
integral is zero. This supplies the regular-tail cancellation in plumbing
A-period normalization.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

theorem regular_disk_period_zero (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (Metric.ball 0 1)) (hclosed : γ 1 = γ 0) :
    (∫ t in (0 : ℝ)..1, f (γ t) * deriv γ t) = 0 := by
  obtain ⟨F, hF⟩ := hf.isExactOn_ball
  have hc : ContinuousOn (fun t => f (γ t) * deriv γ t) (uIcc (0 : ℝ) 1) :=
    (hf.continuousOn.comp hγ.continuous.continuousOn hmem).mul hγ.continuous_deriv_one.continuousOn
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (F ∘ γ) (f (γ t) * deriv γ t) t := by
    intro t ht
    simpa only [smul_eq_mul, mul_comm] using (hF (γ t) (hmem ht)).scomp t
      ((hγ.differentiable (by norm_num)) t).hasDerivAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  simpa only [Function.comp_apply, hclosed, sub_self] using hi

end ArithCoh.Jorgenson.Degeneration.Plumbing
