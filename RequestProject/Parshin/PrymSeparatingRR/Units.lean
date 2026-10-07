import RequestProject.Parshin.PrymSeparatingRR.Expansion
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymSeparatingRR
open PrymArakelovSeparating

/-- An actual analytic unit produces the bounded logarithmic comparison error. -/
theorem analytic_unit_log_limit {X : Type*} {l : Filter X} (u : ℂ → ℂ)
    (hu : AnalyticAt ℂ u 0) (h₀ : u 0 ≠ 0) (z : X → ℂ)
    (hz : Tendsto z l (𝓝 0)) :
    Tendsto (fun x => Real.log ‖u (z x)‖) l (𝓝 (Real.log ‖u 0‖)) := by
  exact (hu.continuousAt.norm.log (norm_ne_zero_iff.mpr h₀)).tendsto.comp hz

theorem analytic_unit_bounded_error {X : Type*} {l : Filter X} (L : X → ℝ)
    (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (h₀ : u 0 ≠ 0)
    (z : X → ℂ) (hz : Tendsto z l (𝓝 0)) :
    LogExpansion l L (fun x => Real.log ‖u (z x)‖) 0 0 := by
  apply logExpansion_of_remainder_limit (r := Real.log ‖u 0‖)
  simpa using analytic_unit_log_limit u hu h₀ z hz

/-- The local parameter length changes by the logarithm of the actual unit. -/
theorem unit_parameter_length (u t : ℂ) (hu : u ≠ 0) (ht : t ≠ 0) :
    -Real.log ‖u*t‖ = -Real.log ‖t‖-Real.log ‖u‖ := by
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr ht)]
  ring

/-- A bounded unit change does not change the normalized linear slope. -/
theorem changed_length_ratio {X : Type*} {l : Filter X} {L L' e : X → ℝ}
    (hL : Tendsto L l atTop) (he : LogExpansion l L e 0 0)
    (hc : ∀ᶠ x in l, L' x = L x-e x) :
    Tendsto (fun x => L' x/L x) l (𝓝 1) := by
  have hid : LogExpansion l L L 1 0 := ⟨0, le_rfl, Eventually.of_forall (by intro x; simp)⟩
  have hs : LogExpansion l L L' 1 0 := by
    simpa using expansion_congr (logExpansion_sub hid he) (hc.mono (fun _ hx => hx.symm))
  exact logExpansion_ratio hL hs

/-- Logarithmic coordinate changes tend to zero when lengths differ by a bounded unit. -/
theorem changed_log_length {X : Type*} {l : Filter X} {L L' e : X → ℝ}
    (hL : Tendsto L l atTop) (he : LogExpansion l L e 0 0)
    (hc : ∀ᶠ x in l, L' x = L x-e x) :
    Tendsto (fun x => Real.log (L' x)-Real.log (L x)) l (𝓝 0) := by
  have hr := changed_length_ratio hL he hc
  have ht := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hr
  simp only [Real.log_one] at ht
  apply ht.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ)),
    hr.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<1))] with x hx hy
  have hp : 0 < L' x := by simpa using (lt_div_iff₀ hx).mp hy
  exact Real.log_div hp.ne' hx.ne'

/-- Two bounded frame-change errors preserve arbitrary linear/log expansions. -/
theorem expansion_change_length {X : Type*} {l : Filter X} {L L' f : X → ℝ}
    {a b : ℝ} (hf : LogExpansion l L f a b)
    (hd : LogExpansion l L (fun x => L x-L' x) 0 0)
    (hlog : LogExpansion l L (fun x => Real.log (L x)-Real.log (L' x)) 0 0) :
    LogExpansion l L' f a b := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hd⟩ := hd
  obtain ⟨E,hE,hlog⟩ := hlog
  refine ⟨C+‖a‖*D+‖b‖*E, by positivity, ?_⟩
  filter_upwards [hf, hd, hlog] with x hx hy hz
  simp only [zero_mul, sub_zero] at hy hz
  calc
    _ = ‖(f x-a*L x-b*Real.log (L x)) + a*(L x-L' x) +
        b*(Real.log (L x)-Real.log (L' x))‖ := by congr 1; ring
    _ ≤ ‖f x-a*L x-b*Real.log (L x)‖ + ‖a*(L x-L' x)‖ +
        ‖b*(Real.log (L x)-Real.log (L' x))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [norm_mul, norm_mul]
      exact add_le_add (add_le_add hx (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

/-- Analytic unit coordinate changes preserve every two-term expansion. -/
theorem analytic_unit_expansion_change {X : Type*} {l : Filter X}
    {L L' f : X → ℝ} {a b : ℝ} (hL : Tendsto L l atTop)
    (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (h₀ : u 0 ≠ 0)
    (z : X → ℂ) (hz : Tendsto z l (𝓝 0))
    (hc : ∀ᶠ x in l, L' x = L x-Real.log ‖u (z x)‖)
    (hf : LogExpansion l L f a b) : LogExpansion l L' f a b := by
  have he := analytic_unit_bounded_error L u hu h₀ z hz
  have hd : LogExpansion l L (fun x => L x-L' x) 0 0 := by
    apply expansion_congr he
    filter_upwards [hc] with x hx
    linarith
  have ht := (changed_log_length hL he hc).neg
  have hlog : LogExpansion l L (fun x => Real.log (L x)-Real.log (L' x)) 0 0 := by
    apply logExpansion_of_remainder_limit (r := 0)
    simpa using ht
  exact expansion_change_length hf hd hlog

end ArithCoh.Parshin.PrymSeparatingRR
