import RequestProject.Parshin.PrymSeparating.AnalyticVanishing
import Mathlib.Topology.Algebra.Order.Field
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymArakelovSeparating

/-- Explicit bounded-remainder local expansion. This is a property of real
functions, not an arithmetic-degree definition or a geometric input package. -/
def LogExpansion {X : Type*} (l : Filter X) (L f : X → ℝ) (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in l, ‖f x-a*L x-b*Real.log (L x)‖ ≤ C

/-- Convergent remainders give bounded remainders; the stronger conclusion
can be used by the actual source Gram limit producer. -/
theorem logExpansion_of_remainder_limit {X : Type*} {l : Filter X}
    {L f : X → ℝ} {a b r : ℝ}
    (h : Tendsto (fun x => f x-a*L x-b*Real.log (L x)) l (𝓝 r)) :
    LogExpansion l L f a b := by
  refine ⟨‖r‖+1,by positivity,?_⟩
  exact (h.norm.eventually (eventually_lt_nhds (lt_add_one ‖r‖))).mono
    (fun _ hx => le_of_lt hx)

theorem logExpansion_add {X : Type*} {l : Filter X} {L f g : X → ℝ}
    {a b c d : ℝ} (hf : LogExpansion l L f a b) (hg : LogExpansion l L g c d) :
    LogExpansion l L (fun x => f x+g x) (a+c) (b+d) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [hf,hg] with x hx hy
  calc
    _ = ‖(f x-a*L x-b*Real.log (L x))+(g x-c*L x-d*Real.log (L x))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hx hy)

theorem logExpansion_smul {X : Type*} {l : Filter X} {L f : X → ℝ}
    {a b : ℝ} (hf : LogExpansion l L f a b) (s : ℝ) :
    LogExpansion l L (fun x => s*f x) (s*a) (s*b) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨‖s‖*C,by positivity,?_⟩
  filter_upwards [hf] with x hx
  calc
    _ = ‖s*(f x-a*L x-b*Real.log (L x))‖ := by congr 1; ring
    _ = ‖s‖*‖f x-a*L x-b*Real.log (L x)‖ := norm_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (norm_nonneg _)

theorem logExpansion_sub {X : Type*} {l : Filter X} {L f g : X → ℝ}
    {a b c d : ℝ} (hf : LogExpansion l L f a b) (hg : LogExpansion l L g c d) :
    LogExpansion l L (fun x => f x-g x) (a-c) (b-d) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using logExpansion_add hf (logExpansion_smul hg (-1))

theorem bounded_error_div_tendsto_zero {X : Type*} {l : Filter X} (L e : X → ℝ)
    (hL : Tendsto L l atTop) (C : ℝ) (he : ∀ᶠ x in l, ‖e x‖ ≤ C) :
    Tendsto (fun x => e x/L x) l (𝓝 0) := by
  apply squeeze_zero_norm' (a:=fun x => C/L x)
  · filter_upwards [he,hL.eventually (eventually_gt_atTop (0:ℝ))] with x hx hpos
    rw [norm_div,Real.norm_of_nonneg (le_of_lt hpos)]
    exact div_le_div_of_nonneg_right hx (le_of_lt hpos)
  · simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_const_nhds (x:=C)).mul hL.inv_tendsto_atTop

/-- A linear-plus-log expansion determines its actual normalized slope,
with any bounded remainder and any complex plumbing phase upstream. -/
theorem logExpansion_ratio {X : Type*} {l : Filter X} {L f : X → ℝ}
    {a b : ℝ} (hL : Tendsto L l atTop) (hf : LogExpansion l L f a b) :
    Tendsto (fun x => f x/L x) l (𝓝 a) := by
  obtain ⟨C,_,he⟩ := hf
  have he0 := bounded_error_div_tendsto_zero L
    (fun x => f x-a*L x-b*Real.log (L x)) hL C he
  have hl0 := (PrymSeparating.logarithmic_term_sublinear b).comp hL
  have ht := ((tendsto_const_nhds (x:=a)).add hl0).add he0
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with x hx
  dsimp only [Function.comp_apply]
  field_simp
  <;> ring

theorem negative_ratio_tendsto_atBot {X : Type*} {l : Filter X} {L f : X → ℝ}
    {a : ℝ} (hL : Tendsto L l atTop)
    (hf : Tendsto (fun x => f x/L x) l (𝓝 a)) (ha : a<0) :
    Tendsto f l atBot := by
  have hb : a<a/2 := by linarith
  apply tendsto_atBot_mono' l (f₂:=fun x => (a/2)*L x)
  · filter_upwards [hf.eventually (eventually_lt_nhds hb),
      hL.eventually (eventually_gt_atTop (0:ℝ))] with x hx hpos
    exact le_of_lt ((div_lt_iff₀ hpos).mp hx)
  · exact hL.const_mul_atTop_of_neg (by linarith : a/2<0)

theorem positive_ratio_tendsto_atTop {X : Type*} {l : Filter X} {L f : X → ℝ}
    {a : ℝ} (hL : Tendsto L l atTop)
    (hf : Tendsto (fun x => f x/L x) l (𝓝 a)) (ha : 0<a) :
    Tendsto f l atTop := by
  have hb : a/2<a := by linarith
  apply tendsto_atTop_mono' l (f₁:=fun x => (a/2)*L x)
  · filter_upwards [hf.eventually (eventually_gt_nhds hb),
      hL.eventually (eventually_gt_atTop (0:ℝ))] with x hx hpos
    exact le_of_lt ((lt_div_iff₀ hpos).mp hx)
  · exact hL.const_mul_atTop (by linarith : 0<a/2)

/-- The prescribed local budget can be evaluated without multiplication,
kernel, or quotient metrics. All metric producers are visible hypotheses. -/
def directBudget (N : ℕ) (source target : ℝ) := -target+(2/(N:ℝ))*source

theorem separating_direct_budget {X : Type*} {l : Filter X} {L E F : X → ℝ}
    (hE : LogExpansion l L E 0 (135/2)) (hF : LogExpansion l L F (4/3) 0) :
    LogExpansion l L (fun x => directBudget 63 (E x) (F x)) (-(4/3)) (15/7) := by
  have h := logExpansion_add (logExpansion_smul hF (-1)) (logExpansion_smul hE (2/63))
  norm_num [directBudget] at h ⊢
  exact h

theorem separating_metric_discrepancy {X : Type*} {l : Filter X} {L F Q : X → ℝ}
    (hF : LogExpansion l L F (4/3) 0) (hQ : LogExpansion l L Q 0 (3/2)) :
    LogExpansion l L (fun x => F x-Q x) (4/3) (-(3/2)) := by
  simpa using logExpansion_sub hF hQ

theorem separating_budget_tendsto_atBot {X : Type*} {l : Filter X} {L E F : X → ℝ}
    (hL : Tendsto L l atTop) (hE : LogExpansion l L E 0 (135/2))
    (hF : LogExpansion l L F (4/3) 0) :
    Tendsto (fun x => directBudget 63 (E x) (F x)) l atBot :=
  negative_ratio_tendsto_atBot hL (logExpansion_ratio hL (separating_direct_budget hE hF)) (by norm_num)

theorem separating_discrepancy_tendsto_atTop {X : Type*} {l : Filter X} {L F Q : X → ℝ}
    (hL : Tendsto L l atTop) (hF : LogExpansion l L F (4/3) 0)
    (hQ : LogExpansion l L Q 0 (3/2)) :
    Tendsto (fun x => F x-Q x) l atTop :=
  positive_ratio_tendsto_atTop hL (logExpansion_ratio hL (separating_metric_discrepancy hF hQ)) (by norm_num)

/-- Exact comparison with the earlier quotient expression; psi is retained. -/
theorem separating_psi_budget_consistency (L psi : ℝ) :
    (9/14)*Real.log L-((4/3)*L-(3/2)*Real.log L+psi)=
      -(4/3)*L+(15/7)*Real.log L-psi := by ring

end ArithCoh.Parshin.PrymArakelovSeparating
