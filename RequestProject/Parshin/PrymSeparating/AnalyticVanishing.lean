import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymSeparating

/-- Actual analytic germs vanishing at the node factor by its parameter;
this is obtained from Taylor's theorem, not an O(t) hypothesis. -/
theorem analytic_vanishing_factor (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hzero : f 0=0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝 0, f z=z*g z := by
  obtain ⟨g,hg,h⟩ := hf.exists_eventuallyEq_sum_add_pow_mul 1
  refine ⟨g,hg,h.mono ?_⟩
  intro z hz
  simpa [hzero] using hz

/-- Any real logarithmic weight is killed by a positive exponential
vanishing rate. This generalizes the integer and half-integer chart weights. -/
theorem weighted_parameter_tendsto (a s : ℝ) (ha : 0 < a) :
    Tendsto (fun L : ℝ => L^s*Real.exp (-a*L)) atTop (𝓝 0) :=
  tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s a ha

/-- A genuine analytic germ along any exponentially small complex plumbing
path has vanishing weighted value. The phase of the path can vary freely. -/
theorem analytic_weighted_vanishing {X : Type*} {l : Filter X}
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hzero : f 0=0)
    (z : X → ℂ) (L : X → ℝ) (a s : ℝ) (ha : 0 < a)
    (hL : Tendsto L l atTop) (hz : Tendsto z l (𝓝 0))
    (hnorm : ∀ᶠ x in l, ‖z x‖=Real.exp (-a*L x)) :
    Tendsto (fun x => (Real.rpow (L x) s : ℂ)*f (z x)) l (𝓝 0) := by
  obtain ⟨g,hg,hfg⟩ := analytic_vanishing_factor f hf hzero
  have hsmall : Tendsto (fun x => (L x)^s*‖z x‖) l (𝓝 0) :=
    ((weighted_parameter_tendsto a s ha).comp hL).congr' (hnorm.mono (fun x hx => by dsimp; rw [hx]))
  have hnormsmall : Tendsto (fun x => ‖(Real.rpow (L x) s : ℂ)*z x‖) l (𝓝 0) := by
    apply hsmall.congr'
    filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with x hx
    simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hx s)]
  have hcomplex := tendsto_zero_iff_norm_tendsto_zero.mpr hnormsmall
  have hprod := hcomplex.mul (hg.continuousAt.tendsto.comp hz)
  simpa only [zero_mul] using hprod.congr' ((hz.eventually hfg).mono (fun x hx => by
    dsimp only [Function.comp_apply]
    rw [hx]; ring))

/-- A local logarithmic packet term is sublinear. No finite thickness or
arithmetic degree is identified with L. -/
theorem logarithmic_term_sublinear (c : ℝ) :
    Tendsto (fun L : ℝ => c*Real.log L/L) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=c)).mul (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
  simpa [mul_div_assoc] using h

end ArithCoh.Parshin.PrymSeparating
