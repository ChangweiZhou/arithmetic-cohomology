module
public import RequestProject.Parshin.Transition.Closing
public import RequestProject.Parshin.Transition.Pell
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace ArithCoh.Parshin.Transition

theorem bounded_scaled_limit {X : Type*} {l : Filter X} {F L : X → ℝ} {c C : ℝ}
    (hL : Tendsto L l atTop) (hF : ∀ x, |F x-c*L x| ≤ C) :
    Tendsto (fun x => F x/L x) l (𝓝 c) := by
  have herr := tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall (fun x => (abs_le.mp (hF x)).1))
    (Eventually.of_forall (fun x => (abs_le.mp (hF x)).2)) hL
  have h := herr.add_const c
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with x hx
  field_simp; ring

theorem bounded_ratio_limit {X : Type*} {l : Filter X} {F D L : X → ℝ} {a b CF CD : ℝ}
    (hL : Tendsto L l atTop) (hb : b ≠ 0)
    (hF : ∀ x, |F x-a*L x| ≤ CF) (hD : ∀ x, |D x-b*L x| ≤ CD) :
    Tendsto (fun x => F x/D x) l (𝓝 (a/b)) := by
  have h := (bounded_scaled_limit hL hF).div (bounded_scaled_limit hL hD) hb
  apply h.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with x hx
  exact div_div_div_cancel_right₀ (ne_of_gt hx) _ _

theorem denominator_atTop {X : Type*} {l : Filter X} {D L : X → ℝ} {b C : ℝ}
    (hL : Tendsto L l atTop) (hb : 0 < b) (hD : ∀ x, |D x-b*L x| ≤ C) :
    Tendsto D l atTop := by
  have h := tendsto_atTop_add_const_right l (-C) (hL.const_mul_atTop hb)
  apply tendsto_atTop_mono (fun x => ?_) h
  have hh := (abs_le.mp (hD x)).1
  linarith

/-- An attained ratio along a divergent discriminant excludes every smaller
coefficient, even with an arbitrary additive constant. -/
theorem no_smaller_coefficient {F D : ℕ → ℝ} {c k C : ℝ}
    (hD : Tendsto D atTop atTop) (hr : Tendsto (fun n => F n/D n) atTop (𝓝 c))
    (hbound : ∀ n, F n ≤ k*D n+C) : c ≤ k := by
  have hC := tendsto_bdd_div_atTop_nhds_zero (Eventually.of_forall (fun _ => le_refl C))
    (Eventually.of_forall (fun _ => le_refl C)) hD
  have hk : Tendsto (fun n => k+C/D n) atTop (𝓝 k) := by simpa using tendsto_const_nhds.add hC
  apply le_of_tendsto_of_tendsto hr hk
  filter_upwards [hD.eventually (eventually_gt_atTop 0)] with n hn
  apply (div_le_iff₀ hn).mpr
  have hh := hbound n
  rw [add_mul,div_mul_cancel₀ _ hn.ne']
  exact hh

/-- Both sharp ratios use the actual unbounded primitive Pell sequence.
Only the finite comparisons and the previously proved global formula enter. -/
theorem pell_endpoints {hyp δ0 Δ e : ℕ → ℝ} {CH C0 C1 Ce : ℝ}
    (hH : ∀ n, |hyp n-Real.log ((pell n).2:ℝ)| ≤ CH)
    (h0 : ∀ n, |δ0 n-2*Real.log (B (pell n).2 (pell n).1:ℝ)| ≤ C0)
    (h1 : ∀ n, |Δ n-δ0 n| ≤ C1)
    (he : ∀ n, |e n-14/9*Real.log (B (pell n).2 (pell n).1:ℝ)| ≤ Ce) :
    Tendsto (fun n => hyp n/δ0 n) atTop (𝓝 (1/4:ℝ)) ∧
    Tendsto (fun n => e n/Δ n) atTop (𝓝 (7/9:ℝ)) ∧
    Tendsto δ0 atTop atTop ∧ Tendsto Δ atTop atTop := by
  have hd0 (n : ℕ) : |δ0 n-4*Real.log ((pell n).2:ℝ)| ≤ C0+2*Real.log 4 := by
    have h := h0 n; have hq := pell_log_offset n
    obtain ⟨hl,hu⟩ := abs_le.mp h
    apply abs_le.mpr; constructor <;> linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have hd (n : ℕ) : |Δ n-4*Real.log ((pell n).2:ℝ)| ≤ C0+2*Real.log 4+C1 := by
    obtain ⟨hl0,hu0⟩ := abs_le.mp (hd0 n); obtain ⟨hl1,hu1⟩ := abs_le.mp (h1 n)
    apply abs_le.mpr; constructor <;> linarith
  have he' (n : ℕ) : |e n-28/9*Real.log ((pell n).2:ℝ)| ≤ Ce+14/9*Real.log 4 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (he n); have hq := pell_log_offset n
    apply abs_le.mpr; constructor <;> linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  refine ⟨?_,?_,denominator_atTop pell_log_atTop (by norm_num) hd0,denominator_atTop pell_log_atTop (by norm_num) hd⟩
  · convert bounded_ratio_limit pell_log_atTop (by norm_num : (4:ℝ) ≠ 0) (a := 1) (by simpa using hH) hd0 using 1 <;> norm_num
  · convert bounded_ratio_limit pell_log_atTop (by norm_num : (4:ℝ) ≠ 0) he' hd using 1 <;> norm_num
/-- Uniform upper bound plus a cofinal attaining sequence gives the literal
limsup in the height filter, without an epsilon loss in the original bound. -/
theorem limsup_endpoint {X : Type*} {l : Filter X} {F D : X → ℝ} {c C : ℝ}
    {seq : ℕ → X} (hD : Tendsto D l atTop)
    (hbound : ∀ x, F x ≤ c*D x+C) (hseq : Tendsto seq atTop l)
    (hlimit : Tendsto (fun n => F (seq n)/D (seq n)) atTop (𝓝 c)) :
    Filter.limsup (fun x => F x/D x) l = c := by
  have hC := tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall (fun _ => le_refl C)) (Eventually.of_forall (fun _ => le_refl C)) hD
  have hg : Tendsto (fun x => c+C/D x) l (𝓝 c) := by simpa using tendsto_const_nhds.add hC
  have upper : ∀ b > c, ∀ᶠ x in l, F x/D x ≤ b := by
    intro b hb
    filter_upwards [hD.eventually (eventually_gt_atTop 0),hg.eventually (eventually_lt_nhds hb)] with x hx hgx
    have hh : F x/D x ≤ c+C/D x := by
      apply (div_le_iff₀ hx).mpr
      rw [add_mul,div_mul_cancel₀ _ hx.ne']
      exact hbound x
    exact hh.trans hgx.le
  have hbounded : l.IsBoundedUnder (· ≤ ·) (fun x => F x/D x) := ⟨c+1,upper (c+1) (by linarith)⟩
  have lower (b : ℝ) (hb : ∀ᶠ x in l, F x/D x ≤ b) : c ≤ b :=
    le_of_tendsto hlimit (hseq.eventually hb)
  have hcobounded : l.IsCoboundedUnder (· ≤ ·) (fun x => F x/D x) := ⟨c,lower⟩
  exact le_antisymm ((limsup_le_iff' hcobounded hbounded).mpr upper)
    (le_limsup_of_le hbounded lower)

end ArithCoh.Parshin.Transition
