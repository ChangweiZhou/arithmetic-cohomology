import RequestProject.Parshin.PrymSeparating.AnalyticVanishing
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymArakelovSeparating

/-- Exponential scaling vanishes when the parameter decay dominates it. -/
theorem exponential_gap_limit {X : Type*} {l : Filter X} (L : X → ℝ)
    (hL : Tendsto L l atTop) (a c : ℝ) (hgap : c<a) :
    Tendsto (fun x => Real.exp (-(a-c)*L x)) l (𝓝 0) := by
  exact Real.tendsto_exp_atBot.comp (hL.const_mul_atTop_of_neg (by linarith : -(a-c)<0))

/-- Actual analytic vanishing supplies the normalized cross-patch limit.
The complex parameter may have arbitrary phase; no O(t) bound is assumed. -/
theorem analytic_exponential_vanishing {X : Type*} {l : Filter X}
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hzero : f 0=0)
    (z : X → ℂ) (L : X → ℝ) (a c : ℝ) (hgap : c<a)
    (hL : Tendsto L l atTop) (hz : Tendsto z l (𝓝 0))
    (hnorm : ∀ᶠ x in l, ‖z x‖=Real.exp (-a*L x)) :
    Tendsto (fun x => (Real.exp (c*L x):ℂ)*f (z x)) l (𝓝 0) := by
  obtain ⟨g,hg,hfg⟩ := PrymSeparating.analytic_vanishing_factor f hf hzero
  have hsmall : Tendsto (fun x => ‖(Real.exp (c*L x):ℂ)*z x‖) l (𝓝 0) := by
    apply (exponential_gap_limit L hL a c hgap).congr'
    filter_upwards [hnorm] with x hx
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),hx,←Real.exp_add]
    congr 1
    ring
  have hz0 := tendsto_zero_iff_norm_tendsto_zero.mpr hsmall
  have h := hz0.mul (hg.continuousAt.tendsto.comp hz)
  simpa only [zero_mul] using h.congr' ((hz.eventually hfg).mono (fun x hx => by
    dsimp only [Function.comp_apply]
    rw [hx]
    ring))

/-- The complementary patch needs only continuity of the unweighted germ. -/
theorem analytic_exponential_decay {X : Type*} {l : Filter X}
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (z : X → ℂ) (L : X → ℝ) (c : ℝ) (hc : 0<c)
    (hL : Tendsto L l atTop) (hz : Tendsto z l (𝓝 0)) :
    Tendsto (fun x => (Real.exp (-c*L x):ℂ)*f (z x)) l (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp (hL.const_mul_atTop_of_neg (by linarith : -c<0))
  have hec := Complex.continuous_ofReal.continuousAt.tendsto.comp he
  simpa using hec.mul (hf.continuousAt.tendsto.comp hz)

theorem separating_T_cross_patch_limit {X : Type*} {l : Filter X}
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hzero : f 0=0)
    (z : X → ℂ) (L : X → ℝ) (hL : Tendsto L l atTop)
    (hz : Tendsto z l (𝓝 0)) (hnorm : ∀ᶠ x in l, ‖z x‖=Real.exp (-L x)) :
    Tendsto (fun x => (Real.exp (L x/3):ℂ)*f (z x)) l (𝓝 0) := by
  simpa only [one_mul,one_div_mul_eq_div] using
    analytic_exponential_vanishing f hf hzero z L 1 (1/3) (by norm_num) hL hz
      (hnorm.mono (fun x hx => by simpa using hx))

theorem separating_X_cross_patch_limit {X : Type*} {l : Filter X}
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (z : X → ℂ) (L : X → ℝ) (hL : Tendsto L l atTop) (hz : Tendsto z l (𝓝 0)) :
    Tendsto (fun x => (Real.exp (-L x/3):ℂ)*f (z x)) l (𝓝 0) := by
  simpa only [neg_mul,one_div_mul_eq_div,neg_div] using
    analytic_exponential_decay f hf z L (1/3) (by norm_num) hL hz

end ArithCoh.Parshin.PrymArakelovSeparating
