module
public import RequestProject.Parshin.Atlas.Inputs
public import Mathlib.Topology.Order.LiminfLimsup
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter
namespace ArithCoh.Parshin.Atlas

theorem discriminant_proper {S : Type*} {f : Filter S} {H Δ : S → ℝ} {C : ℝ}
    (hH : Tendsto H f atTop) (hbound : ∀ x, 6*H x-C ≤ Δ x) : Tendsto Δ f atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hH.eventually_ge_atTop ((b+C)/6)] with x hx
  have hb := hbound x
  nlinarith


/-- Roth and the convergent lower estimate squeeze the proximity exponent. -/
theorem proximity_ratio_limit {V L : ℕ → ℝ}
    (hV : Tendsto V atTop atTop)
    (hupper : ∀ η : ℝ, 0 < η → ∃ B : ℝ, ∀ n, L n ≤ (2+η)*V n+B)
    (hlower : ∀ n, 2*V n ≤ L n) :
    Tendsto (fun n => L n/V n) atTop (nhds 2) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [hV.eventually_gt_atTop 0] with n hn
    apply (lt_div_iff₀ hn).mpr
    have h := hlower n
    nlinarith
  · intro b hb
    let η := (b-2)/2
    have hη : 0 < η := by dsimp [η]; linarith
    rcases hupper η hη with ⟨B,hB⟩
    have hsmall := (hV.const_div_atTop B).eventually_lt_const hη
    filter_upwards [hV.eventually_gt_atTop 0,hsmall] with n hn hs
    apply (div_lt_iff₀ hn).mpr
    have hbs := (div_lt_iff₀ hn).mp hs
    have h := hB n
    dsimp [η] at *
    nlinarith

/-- Bounded index and local remainders disappear after division by log v. -/
theorem node_sequence_limits {V L Δ e J rD re : ℕ → ℝ} {CD CE CJ : ℝ}
    (hV : Tendsto V atTop atTop)
    (hL : Tendsto (fun n => L n/V n) atTop (nhds 2))
    (hD : ∀ n, Δ n = 27*V n-L n+rD n)
    (he : ∀ n, e n+12*J n = 9*V n-2/9*L n+re n)
    (hrD : ∀ n, |rD n| ≤ CD) (hre : ∀ n, |re n| ≤ CE)
    (hJ : ∀ n, |J n| ≤ CJ) :
    Tendsto (fun n => Δ n/V n) atTop (nhds 25) ∧
    Tendsto (fun n => e n/V n) atTop (nhds (77/9)) := by
  have bounded_div {r : ℕ → ℝ} {C : ℝ} (hr : ∀ n, |r n| ≤ C) :
      Tendsto (fun n => r n/V n) atTop (nhds 0) := by
    apply squeeze_zero_norm' ?_ (hV.const_div_atTop C)
    filter_upwards [hV.eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (hr n) hn.le
  have hd := bounded_div hrD
  have he' := bounded_div hre
  have hj := bounded_div hJ
  have hvn := hV.eventually_ne_atTop 0
  constructor
  · have h := ((tendsto_const_nhds (x := (27:ℝ))).sub hL).add hd
    convert h.congr' ?_ using 1 <;> try norm_num
    filter_upwards [hvn] with n hn
    rw [hD n]
    field_simp
  · have h := (((tendsto_const_nhds (x := (9:ℝ))).sub (hL.const_mul (2/9:ℝ))).add he').sub (hj.const_mul 12)
    convert h.congr' ?_ using 1 <;> try norm_num
    filter_upwards [hvn] with n hn
    have hh := he n
    have heq : e n = 9*V n-2/9*L n+re n-12*J n := by linarith
    rw [heq]
    field_simp

theorem sharp_sequence_ratio {V Δ e : ℕ → ℝ}
    (hD : Tendsto (fun n => Δ n/V n) atTop (nhds 25))
    (he : Tendsto (fun n => e n/V n) atTop (nhds (77/9)))
    (hV : ∀ᶠ n in atTop, V n ≠ 0) :
    Tendsto (fun n => e n/Δ n) atTop (nhds (77/225)) := by
  have h := he.div hD (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [hV] with n hn
  simp [div_div_div_cancel_right₀ hn]

/-- Sharpness excludes every smaller coefficient with a bounded additive error. -/
theorem no_smaller_coefficient {Δ e : ℕ → ℝ} {c K : ℝ}
    (hc : c < 77/225) (hD : Tendsto Δ atTop atTop)
    (hratio : Tendsto (fun n => e n/Δ n) atTop (nhds (77/225))) :
    ¬ (∀ n, e n ≤ c*Δ n+K) := by
  intro h
  have hlim := (tendsto_const_nhds (x := c)).add (hD.const_div_atTop K)
  have hle : ∀ᶠ n in atTop, e n/Δ n ≤ c+K/Δ n := by
    filter_upwards [hD.eventually_gt_atTop 0] with n hn
    apply (div_le_iff₀ hn).mpr
    have hh := h n
    field_simp
    nlinarith
  have hh := le_of_tendsto_of_tendsto hratio hlim hle
  norm_num at hh
  linarith
/-- The height filter is represented by f; a cofinal approximating sequence
 supplies the lower bound, while uniform epsilon bounds supply the upper bound. -/
theorem global_limsup {S : Type*} {f : Filter S} [f.NeBot]
    {Δ e : S → ℝ} {c : ℝ}
    (hD : Tendsto Δ f atTop)
    (hupper : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ x, e x ≤ (c+ε)*Δ x+K)
    (seq : ℕ → S) (hseq : Tendsto seq atTop f)
    (hratio : Tendsto (fun n => e (seq n)/Δ (seq n)) atTop (nhds c)) :
    Filter.limsup (fun x => e x/Δ x) f = c := by
  have hev : ∀ b > c, ∀ᶠ x in f, e x/Δ x < b := by
    intro b hb
    let ε := (b-c)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    rcases hupper ε hε with ⟨K,hK⟩
    have hsmall := (hD.const_div_atTop K).eventually_lt_const hε
    filter_upwards [hD.eventually_gt_atTop 0,hsmall] with x hx hs
    apply (div_lt_iff₀ hx).mpr
    have hKs := (div_lt_iff₀ hx).mp hs
    have hh := hK x
    dsimp [ε] at *
    nlinarith
  have hfreq : ∀ b < c, ∃ᶠ x in f, b < e x/Δ x := by
    intro b hb
    exact hseq.frequently (hratio.eventually (eventually_gt_nhds hb)).frequently
  have hco : f.IsCoboundedUnder (· ≤ ·) (fun x => e x/Δ x) :=
    IsCoboundedUnder.of_frequently_ge
      ((hfreq (c-1) (by linarith)).mono (fun _ h => h.le))
  have hbd : f.IsBoundedUnder (· ≤ ·) (fun x => e x/Δ x) :=
    ⟨c+1,(hev (c+1) (by linarith)).mono (fun _ h => h.le)⟩
  exact le_antisymm ((limsup_le_iff hco hbd).mpr hev) ((le_limsup_iff hco hbd).mpr hfreq)
end ArithCoh.Parshin.Atlas
