module

public import RequestProject.Jorgenson.Degeneration.FayRegularKernelSewing
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Reading bounded coefficients from equality on a marked annulus

Analytic continuation from the actual exterior annulus identifies the full
disk functions. Uniqueness of their actual power series then identifies every
bounded coefficient with the actual Cauchy coefficient of the regular tail.
-/

@[expose] public noncomputable section

open Set Topology Complex
open scoped ENNReal NNReal

namespace ArithCoh.Jorgenson.Degeneration.Fay

theorem disk_eq_of_exterior_annulus {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (heq : ∀ z : ℂ, (1 / 4 : ℝ) < ‖z‖ → ‖z‖ < 1 → f z = g z) :
    EqOn f g (Metric.ball 0 1) := by
  have hneigh : f =ᶠ[𝓝 (1 / 2 : ℂ)] g := by
    have hO : IsOpen {z : ℂ | (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 1} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hm : (1 / 2 : ℂ) ∈ {z : ℂ | (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 1} := by norm_num
    filter_upwards [hO.mem_nhds hm] with z hz
    exact heq z hz.1 hz.2
  exact (hf.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd Metric.isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected
    (by norm_num : (1 / 2 : ℂ) ∈ Metric.ball 0 1) hneigh

theorem bounded_coefficient_eq_circleCoefficient (a : CoeffSpace) (i : Fin 2)
    (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.closedBall 0 1))
    (heq : EqOn (coefficientFunction a i) g (Metric.ball 0 1)) (n : ℕ) :
    a (i, n) = circleCoefficient g 1 n := by
  have hr : 0 < (coefficientSeries a i).radius :=
    lt_of_lt_of_le (by norm_num) (coefficientSeries_radius a i)
  have hp : HasFPowerSeriesAt (coefficientFunction a i) (coefficientSeries a i) 0 :=
    ((coefficientSeries a i).hasFPowerSeriesOnBall hr).hasFPowerSeriesAt
  have hevent : coefficientFunction a i =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
    exact heq hz
  have hc := circleCoefficient_eq_series 1 (by norm_num) hg (hp.congr hevent) n
  simpa only [coefficientSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    Finset.prod_const_one, one_smul, smul_eq_mul, one_pow, mul_one] using hc.symm

end ArithCoh.Jorgenson.Degeneration.Fay
