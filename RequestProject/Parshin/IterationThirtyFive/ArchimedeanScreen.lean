import RequestProject.Parshin.IterationThirtyFour.ProfileTransport
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyFive
open Filter Topology

/-- Converts a bounded residual into a genuine normalized limit. -/
theorem bounded_residual_slope {ι : Type*} {l : Filter ι} {L f : ι→ℝ}
    {a C : ℝ} (hL : Tendsto L l atTop)
    (he : ∀ᶠ x in l, |f x-a*L x|≤C) :
    Tendsto (fun x => f x/L x) l (𝓝 a) := by
  have hbound : ∀ᶠ x in l, |f x/L x-a|≤C/L x := by
    filter_upwards [he,hL.eventually_gt_atTop 0] with x hx hpos
    have hi : f x/L x-a=(f x-a*L x)/L x := by field_simp
    rw [hi,abs_div,abs_of_pos hpos]
    exact (div_le_div_iff_of_pos_right hpos).mpr hx
  have hzero : Tendsto (fun x => |f x/L x-a|) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _=>abs_nonneg _) hbound
      (tendsto_const_nhds.div_atTop hL)
  simpa only [Real.norm_eq_abs] using
    (tendsto_iff_norm_sub_tendsto_zero.mpr hzero)

/-- The unresolved XXXIV profiles are explicit premises. The log-log term
is eliminated by the proved real logarithm limit, not by a formal O(1) claim. -/
theorem xxxiv_normalized_profiles {ι : Type*} {l : Filter ι} {L W δ : ι→ℝ}
    {CW Cδ : ℝ} (hL : Tendsto L l atTop)
    (hW : ∀ᶠ x in l, |W x-(157/9)*L x|≤CW)
    (hδ : ∀ᶠ x in l, |δ x-(14/9)*L x+6*Real.log (L x)|≤Cδ) :
    Tendsto (fun x=>W x/L x) l (𝓝 (157/9)) ∧
    Tendsto (fun x=>δ x/L x) l (𝓝 (14/9)) := by
  refine ⟨bounded_residual_slope hL hW,?_⟩
  have hp := bounded_residual_slope (a:=14/9) (C:=Cδ) (f:=fun x=>δ x+6*Real.log (L x)) hL
    (hδ.mono fun x hx=>by convert hx using 1;congr 1;ring)
  have hlog : Tendsto (fun x=>Real.log (L x)/L x) l (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hL
  have he := hp.sub (hlog.const_mul 6)
  convert he using 1
  · ext x;dsimp;ring
  · norm_num

/-- A family-level stopping theorem for arbitrary nonnegative finite cost.
It does not require any assumed asymptotic for the finite cost. -/
theorem archimedean_no_go {ι : Type*} {l : Filter ι} {L W δ R : ι→ℝ}
    {w α c : ℝ} (hL : Tendsto L l atTop)
    (hW : Tendsto (fun x=>W x/L x) l (𝓝 w))
    (hδ : Tendsto (fun x=>δ x/L x) l (𝓝 α))
    (hR : ∀ᶠ x in l, 0≤R x) (hc : 0≤c) (hneg : w<c*α) :
    Tendsto (fun x=>W x-c*(R x+|δ x|)) l atBot := by
  have hq := hW.sub (hδ.const_mul c)
  have hupper : ∀ᶠ x in l, W x/L x-c*(δ x/L x)<(w-c*α)/2 :=
    hq.eventually (gt_mem_nhds (by linarith))
  apply tendsto_atBot_mono' l _
    (hL.const_mul_atTop_of_neg (by linarith : (w-c*α)/2<0))
  filter_upwards [hupper,hR,hL.eventually_gt_atTop 0] with x hu hr hl
  have hi : W x-c*δ x=L x*(W x/L x-c*(δ x/L x)) := by field_simp
  have hm := mul_le_mul_of_nonneg_left hu.le hl.le
  have ha := mul_le_mul_of_nonneg_left (le_abs_self (δ x)) hc
  have hf := mul_nonneg hc hr
  rw [←hi] at hm
  nlinarith

/-- Eventual epsilon upper bounds give the claimed limsup screen without
assuming convergence of R/L. -/
theorem archimedean_ratio_bound {ι : Type*} {l : Filter ι} {L W δ R : ι→ℝ}
    {w α : ℝ} (hL : Tendsto L l atTop)
    (hW : Tendsto (fun x=>W x/L x) l (𝓝 w))
    (hδ : Tendsto (fun x=>δ x/L x) l (𝓝 α))
    (hR : ∀ᶠ x in l, 0≤R x) (hw : 0<w) (ha : 0<α) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ x in l, W x/(R x+|δ x|+1)≤w/α+ε := by
  have hinv : Tendsto (fun x=>1/L x) l (𝓝 0) := tendsto_const_nhds.div_atTop hL
  have hden : Tendsto (fun x=>(δ x+1)/L x) l (𝓝 α) := by
    convert hδ.add hinv using 1 <;>simp [add_div]
  have hratio : Tendsto (fun x=>W x/(δ x+1)) l (𝓝 (w/α)) := by
    apply (hW.div hden ha.ne').congr'
    filter_upwards [hL.eventually_gt_atTop 0] with x hx
    change (W x/L x)/((δ x+1)/L x)=W x/(δ x+1)
    field_simp [ne_of_gt hx]
  have hwpos : ∀ᶠ x in l, 0≤W x := by
    filter_upwards [hW.eventually (lt_mem_nhds (by linarith : w/2<w)),
      hL.eventually_gt_atTop 0] with x hx hl
    have he := (lt_div_iff₀ hl).mp hx
    nlinarith
  have hdpos : ∀ᶠ x in l, 0<δ x := by
    filter_upwards [hδ.eventually (lt_mem_nhds (by linarith : α/2<α)),
      hL.eventually_gt_atTop 0] with x hx hl
    have he := (lt_div_iff₀ hl).mp hx
    nlinarith
  intro ε hε
  filter_upwards [hratio.eventually (gt_mem_nhds (by linarith : w/α<w/α+ε)),hR,hwpos,hdpos]
    with x hx hr hwp hdp
  have hd : δ x+1≤R x+|δ x|+1 := by linarith [le_abs_self (δ x)]
  exact (div_le_div_of_nonneg_left hwp (by linarith) hd).trans hx.le

/-- Specialization of the stopping theorem to the XXXIV predicted slopes. -/
theorem xxxiv_archimedean_no_go {ι : Type*} {l : Filter ι} {L W δ R : ι→ℝ}
    {CW Cδ c : ℝ} (hL : Tendsto L l atTop)
    (hW : ∀ᶠ x in l, |W x-(157/9)*L x|≤CW)
    (hδ : ∀ᶠ x in l, |δ x-(14/9)*L x+6*Real.log (L x)|≤Cδ)
    (hR : ∀ᶠ x in l, 0≤R x) (hc : 157/14<c) :
    Tendsto (fun x=>W x-c*(R x+|δ x|)) l atBot := by
  have hp := xxxiv_normalized_profiles hL hW hδ
  exact archimedean_no_go hL hp.1 hp.2 hR (by linarith) (by nlinarith)
end ArithCoh.Parshin.IterationThirtyFive
