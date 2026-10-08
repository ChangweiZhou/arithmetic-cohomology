import RequestProject.Parshin.Transition.Asymptotics

/-!
Numerical consequences of a Roth-type boundary-proximity estimate for the
double-conic pencil.  The functions below are scalar inputs: this file does
not construct an arithmetic model, prove Roth's theorem, or identify a
Hodge/Quillen norm.  In particular the final ratio inequalities are derived
from the two independent bounded comparison errors, rather than assumed.

All statements work with an arbitrary parameter filter.  Cofinal endpoint
witnesses can therefore recover the literal height-filter liminf/limsup,
not just limits on two individual sequences.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace ArithCoh.Parshin.PrymRothSlope

def slope (t : ℝ) : ℝ := (10-(2/9:ℝ)*t)/(26-t)

theorem slope_zero : slope 0 = 5/13 := by norm_num [slope]

theorem slope_two : slope 2 = 43/108 := by norm_num [slope]

/-- Monotonicity is an exact cross-multiplication calculation. -/
theorem slope_strictMono : StrictMonoOn slope (Set.Iio (26:ℝ)) := by
  intro s hs t ht hst
  have hs' : 0 < 26-s := by change s < 26 at hs; linarith
  have ht' : 0 < 26-t := by change t < 26 at ht; linarith
  change (10-(2/9:ℝ)*s)/(26-s) < (10-(2/9:ℝ)*t)/(26-t)
  apply (div_lt_div_iff₀ hs' ht').mpr
  nlinarith

theorem slope_on_interval {t : ℝ} (hlo : 0 ≤ t) (hhi : t ≤ 2) :
    (5/13:ℝ) ≤ slope t ∧ slope t ≤ 43/108 := by
  have hm := slope_strictMono.monotoneOn
  constructor
  · rw [← slope_zero]
    exact hm (by norm_num) (by simp; linarith) hlo
  · rw [← slope_two]
    exact hm (by simp; linarith) (by norm_num) hhi

/-- A single proximity limit determines both normalized invariants and
their ratio, despite independent uniformly bounded comparison errors. -/
theorem proximity_ratio_limit
    {X : Type*} {l : Filter X} {H L D W : X → ℝ} {t CD CW : ℝ}
    (hH : Tendsto H l atTop)
    (hL : Tendsto (fun x => L x/H x) l (𝓝 t))
    (hD : ∀ x, |D x-(26*H x-L x)| ≤ CD)
    (hW : ∀ x, |W x-(10*H x-(2/9:ℝ)*L x)| ≤ CW)
    (ht : t < 26) :
    Tendsto (fun x => D x/H x) l (𝓝 (26-t)) ∧
    Tendsto (fun x => W x/H x) l (𝓝 (10-(2/9:ℝ)*t)) ∧
    Tendsto (fun x => W x/D x) l (𝓝 (slope t)) ∧
    Tendsto D l atTop := by
  have heD := tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall (fun x => (abs_le.mp (hD x)).1))
    (Eventually.of_forall (fun x => (abs_le.mp (hD x)).2)) hH
  have heW := tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall (fun x => (abs_le.mp (hW x)).1))
    (Eventually.of_forall (fun x => (abs_le.mp (hW x)).2)) hH
  have hd : Tendsto (fun x => D x/H x) l (𝓝 (26-t)) := by
    have hh := ((tendsto_const_nhds (x := (26:ℝ))).sub hL).add heD
    simp only [add_zero] at hh
    apply hh.congr'
    filter_upwards [hH.eventually (eventually_gt_atTop 0)] with x hx
    field_simp [ne_of_gt hx]
    <;> ring
  have hw : Tendsto (fun x => W x/H x) l (𝓝 (10-(2/9:ℝ)*t)) := by
    have hh := ((tendsto_const_nhds (x := (10:ℝ))).sub
      ((tendsto_const_nhds (x:=(2/9:ℝ))).mul hL)).add heW
    simp only [add_zero] at hh
    apply hh.congr'
    filter_upwards [hH.eventually (eventually_gt_atTop 0)] with x hx
    field_simp [ne_of_gt hx]
    <;> ring
  refine ⟨hd, hw, ?_, ?_⟩
  · have hr := hw.div hd (by linarith : 26-t ≠ 0)
    apply hr.congr'
    filter_upwards [hH.eventually (eventually_gt_atTop 0)] with x hx
    exact div_div_div_cancel_right₀ (ne_of_gt hx) _ _
  · apply tendsto_atTop_mono' l (f₁ := fun x => ((26-t)/2)*H x)
    · filter_upwards [hd.eventually (eventually_gt_nhds (by linarith :
        (26-t)/2 < 26-t)), hH.eventually (eventually_gt_atTop 0)] with x hx hp
      exact ((lt_div_iff₀ hp).mp hx).le
    · exact hH.const_mul_atTop (by linarith : 0 < (26-t)/2)

/-- The linear combination of the two comparison errors remains bounded. -/
theorem ratio_linear_error
    {D W H L CD CW : ℝ} (c : ℝ)
    (hD : |D-(26*H-L)| ≤ CD)
    (hW : |W-(10*H-(2/9:ℝ)*L)| ≤ CW) :
    |W-c*D-((10-26*c)*H+(c-2/9)*L)| ≤ CW+|c| * CD := by
  have heq : W-c*D-((10-26*c)*H+(c-2/9)*L) =
      (W-(10*H-(2/9:ℝ)*L))-c*(D-(26*H-L)) := by ring
  rw [heq]
  calc
    _ ≤ |W-(10*H-(2/9:ℝ)*L)|+|c*(D-(26*H-L))| := abs_sub _ _
    _ ≤ CW+|c| * CD := by
      rw [abs_mul]
      exact add_le_add hW (mul_le_mul_of_nonneg_left hD (abs_nonneg c))

/-- Any bounded lower normalization of proximity is sufficient; replacing
it by a nonnegative proximity is unnecessary. -/
theorem ratio_lower_linear
    {D W H L CD CW CL : ℝ}
    (hD : |D-(26*H-L)| ≤ CD)
    (hW : |W-(10*H-(2/9:ℝ)*L)| ≤ CW)
    (hL : -CL ≤ L) :
    (5/13:ℝ)*D-(CW+(5/13:ℝ)*CD+(19/117:ℝ)*CL) ≤ W := by
  have he := (abs_le.mp (ratio_linear_error (5/13) hD hW)).1
  norm_num at he
  linarith

/-- A Roth-type upper bound with just epsilon=1 already forces the actual
comparison denominator to diverge. -/
theorem denominator_diverges
    {X : Type*} {l : Filter X} {H L D : X → ℝ} {CD : ℝ}
    (hH : Tendsto H l atTop)
    (hD : ∀ x, |D x-(26*H x-L x)| ≤ CD)
    (hRoth : ∀ ε > (0:ℝ), ∃ C : ℝ, ∀ x, L x ≤ (2+ε)*H x+C) :
    Tendsto D l atTop := by
  obtain ⟨C, hC⟩ := hRoth 1 (by norm_num)
  have hh := tendsto_atTop_add_const_right l (-C-CD)
    (hH.const_mul_atTop (by norm_num : (0:ℝ) < 23))
  apply tendsto_atTop_mono (fun x => ?_) hh
  have hd := (abs_le.mp (hD x)).1
  have hl := hC x
  linarith

theorem ratio_eventually_lower
    {X : Type*} {l : Filter X} {H L D W : X → ℝ} {CD CW CL : ℝ}
    (hDtop : Tendsto D l atTop)
    (hD : ∀ x, |D x-(26*H x-L x)| ≤ CD)
    (hW : ∀ x, |W x-(10*H x-(2/9:ℝ)*L x)| ≤ CW)
    (hL : ∀ x, -CL ≤ L x) :
    ∀ b < (5/13:ℝ), ∀ᶠ x in l, b ≤ W x/D x := by
  let E := CW+(5/13:ℝ)*CD+(19/117:ℝ)*CL
  have he := tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall (fun _ => le_refl E))
    (Eventually.of_forall (fun _ => le_refl E)) hDtop
  have hg : Tendsto (fun x => (5/13:ℝ)-E/D x) l (𝓝 (5/13:ℝ)) := by
    simpa using tendsto_const_nhds.sub he
  intro b hb
  filter_upwards [hDtop.eventually (eventually_gt_atTop 0),
    hg.eventually (eventually_gt_nhds hb)] with x hd hbx
  apply hbx.le.trans
  apply (le_div_iff₀ hd).mpr
  rw [sub_mul, div_mul_cancel₀ _ hd.ne']
  exact ratio_lower_linear (hD x) (hW x) (hL x)

/-- For every strictly larger slope, choose epsilon from the slope margin.
This derives an eventual ratio bound without assuming such a bound. -/
theorem ratio_eventually_upper
    {X : Type*} {l : Filter X} {H L D W : X → ℝ} {CD CW : ℝ}
    (hH : Tendsto H l atTop)
    (hD : ∀ x, |D x-(26*H x-L x)| ≤ CD)
    (hW : ∀ x, |W x-(10*H x-(2/9:ℝ)*L x)| ≤ CW)
    (hRoth : ∀ ε > (0:ℝ), ∃ C : ℝ, ∀ x, L x ≤ (2+ε)*H x+C) :
    ∀ c > (43/108:ℝ), ∀ᶠ x in l, W x/D x ≤ c := by
  intro c hc
  let d := c-(43/108:ℝ)
  let q := c-(2/9:ℝ)
  let ε := d/q
  have hd : 0 < d := by dsimp [d]; linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hε : 0 < ε := div_pos hd hq
  obtain ⟨C, hC⟩ := hRoth ε hε
  have hqε : q*ε = d := by
    dsimp [ε]
    field_simp [hq.ne'] <;> ring
  let E := CW+|c| * CD+q*C
  have hcoefficient : (10-26*c)+q*(2+ε) = -23*d := by
    dsimp [q, d] at *
    nlinarith [hqε]
  have hbound (x : X) : W x-c*D x ≤ -23*d*H x+E := by
    have he := (abs_le.mp (ratio_linear_error c (hD x) (hW x))).2
    have hl := mul_le_mul_of_nonneg_left (hC x) hq.le
    have heq : (10-26*c)*H x+q*((2+ε)*H x+C) =
        -23*d*H x+q*C := by
      calc
        _ = ((10-26*c)+q*(2+ε))*H x+q*C := by ring
        _ = _ := by rw [hcoefficient]
    calc
      W x-c*D x ≤ (10-26*c)*H x+q*L x+(CW+|c| * CD) := by
        dsimp [q]
        linarith
      _ ≤ (10-26*c)*H x+q*((2+ε)*H x+C)+(CW+|c| * CD) :=
        by linarith
      _ = -23*d*H x+E := by rw [heq]; dsimp [E]; ring
  have hDtop := denominator_diverges hH hD hRoth
  filter_upwards [hH.eventually (eventually_ge_atTop ((E+1)/(23*d))),
    hDtop.eventually (eventually_gt_atTop 0)] with x hx hDx
  have hlarge : E+1 ≤ 23*d*H x := by
    have hh := (div_le_iff₀ (by positivity : 0 < 23*d)).mp hx
    rwa [mul_comm (H x) (23*d)] at hh
  apply (div_le_iff₀ hDx).mpr
  have hh := hbound x
  linarith

/-- Uniform conditional slope range on any nontrivial height filter. -/
theorem ratio_liminf_limsup
    {X : Type*} {l : Filter X} [NeBot l] {H L D W : X → ℝ} {CD CW CL : ℝ}
    (hH : Tendsto H l atTop)
    (hD : ∀ x, |D x-(26*H x-L x)| ≤ CD)
    (hW : ∀ x, |W x-(10*H x-(2/9:ℝ)*L x)| ≤ CW)
    (hL : ∀ x, -CL ≤ L x)
    (hRoth : ∀ ε > (0:ℝ), ∃ C : ℝ, ∀ x, L x ≤ (2+ε)*H x+C) :
    (5/13:ℝ) ≤ liminf (fun x => W x/D x) l ∧
    liminf (fun x => W x/D x) l ≤ limsup (fun x => W x/D x) l ∧
    limsup (fun x => W x/D x) l ≤ (43/108:ℝ) := by
  have hDtop := denominator_diverges hH hD hRoth
  have hlo := ratio_eventually_lower hDtop hD hW hL
  have hup := ratio_eventually_upper hH hD hW hRoth
  have hbup : l.IsBoundedUnder (· ≤ ·) (fun x => W x/D x) :=
    ⟨43/108+1, hup _ (by norm_num)⟩
  have hblo : l.IsBoundedUnder (· ≥ ·) (fun x => W x/D x) :=
    ⟨5/13-1, hlo _ (by norm_num)⟩
  exact ⟨(le_liminf_iff' hbup.isCobounded_flip hblo).mpr hlo,
    liminf_le_limsup hbup hblo,
    (limsup_le_iff' hblo.isCobounded_flip hbup).mpr hup⟩

/-- Lower-level cofinal proximity witnesses turn the range into the exact
height-filter endpoints. Neither of their final W/D limits is an input. -/
theorem ratio_sharp_endpoints
    {X : Type*} {l : Filter X} [NeBot l] {H L D W : X → ℝ} {CD CW CL : ℝ}
    (hH : Tendsto H l atTop)
    (hD : ∀ x, |D x-(26*H x-L x)| ≤ CD)
    (hW : ∀ x, |W x-(10*H x-(2/9:ℝ)*L x)| ≤ CW)
    (hL : ∀ x, -CL ≤ L x)
    (hRoth : ∀ ε > (0:ℝ), ∃ C : ℝ, ∀ x, L x ≤ (2+ε)*H x+C)
    (seq₀ seq₂ : ℕ → X)
    (hseq₀ : Tendsto seq₀ atTop l) (hseq₂ : Tendsto seq₂ atTop l)
    (hzero : Tendsto (fun n => L (seq₀ n)/H (seq₀ n)) atTop (𝓝 0))
    (htwo : Tendsto (fun n => L (seq₂ n)/H (seq₂ n)) atTop (𝓝 2)) :
    liminf (fun x => W x/D x) l = (5/13:ℝ) ∧
    limsup (fun x => W x/D x) l = (43/108:ℝ) := by
  have hr₀ := (proximity_ratio_limit (hH.comp hseq₀) hzero
    (fun n => hD (seq₀ n)) (fun n => hW (seq₀ n)) (by norm_num : (0:ℝ) < 26)).2.2.1
  have hr₂ := (proximity_ratio_limit (hH.comp hseq₂) htwo
    (fun n => hD (seq₂ n)) (fun n => hW (seq₂ n)) (by norm_num : (2:ℝ) < 26)).2.2.1
  rw [slope_zero] at hr₀
  rw [slope_two] at hr₂
  have hrange := ratio_liminf_limsup hH hD hW hL hRoth
  have hDtop := denominator_diverges hH hD hRoth
  have hbup : l.IsBoundedUnder (· ≤ ·) (fun x => W x/D x) :=
    ⟨43/108+1, ratio_eventually_upper hH hD hW hRoth _ (by norm_num)⟩
  have hblo : l.IsBoundedUnder (· ≥ ·) (fun x => W x/D x) :=
    ⟨5/13-1, ratio_eventually_lower hDtop hD hW hL _ (by norm_num)⟩
  refine ⟨le_antisymm ?_ hrange.1, le_antisymm hrange.2.2 ?_⟩
  · exact liminf_le_of_le hblo (fun b hb => ge_of_tendsto hr₀ (hseq₀.eventually hb))
  · exact le_limsup_of_le hbup (fun b hb => le_of_tendsto hr₂ (hseq₂.eventually hb))

end ArithCoh.Parshin.PrymRothSlope
