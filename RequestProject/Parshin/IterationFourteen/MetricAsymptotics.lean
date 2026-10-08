import RequestProject.Parshin.IterationFourteen.PlumbingAlgebra

set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.IterationFourteen

/-- Model of the known one-node delta asymptotic. This is not the definition
of an actual curve's Faltings delta and does not assert the external theorem. -/
def deltaProfile (L : ℝ) : ℝ := (11/9:ℝ)*L-6*Real.log L

theorem genus_three_delta_coefficient : ((4*3-1)/(3*3):ℝ)=11/9 := by norm_num

theorem log_leading_ratio {A : Type*} {l : Filter A}
    (D L : A → ℝ) {c : ℝ} (hc : 0<c)
    (hL : Tendsto L l atTop) (hD : Tendsto (fun a => D a/L a) l (𝓝 c)) :
    Tendsto (fun a => Real.log (D a)-Real.log (L a)) l (𝓝 (Real.log c)) := by
  have hlog := (Real.continuousAt_log (ne_of_gt hc)).tendsto.comp hD
  have he : (fun a => Real.log (D a)-Real.log (L a)) =ᶠ[l]
      (fun a => Real.log (D a/L a)) := by
    filter_upwards [hL.eventually (eventually_gt_atTop 0),
      hD.eventually (eventually_gt_nhds hc)] with a hla hda
    have hdne : D a≠0 := by
      intro h
      rw [h,zero_div] at hda
      exact (lt_irrefl (0:ℝ)) hda
    exact (Real.log_div hdne (ne_of_gt hla)).symm
  exact hlog.congr' he.symm

/-- Derive log-log cancellation from two separate analytic inputs. Neither
input is hidden in an axiom or supplied as the final corrected bound. -/
theorem metric_cancellation_limit {A : Type*} {l : Filter A}
    (D L delta : A → ℝ) {c d : ℝ} (hc : 0<c)
    (hL : Tendsto L l atTop) (hD : Tendsto (fun a => D a/L a) l (𝓝 c))
    (hdelta : Tendsto (fun a => delta a-deltaProfile (L a)) l (𝓝 d)) :
    Tendsto (fun a => 12*(-(1/2:ℝ)*Real.log (D a))-delta a+(11/9:ℝ)*L a)
      l (𝓝 (-6*Real.log c-d)) := by
  have hl := log_leading_ratio D L hc hL hD
  have ht := ((tendsto_const_nhds (x:=(-6:ℝ))).mul hl).sub hdelta
  convert ht using 1
  funext a
  unfold deltaProfile
  ring

/-- A bounded delta error suffices; no convergence of the constant term is
necessary for an O(1) cancellation conclusion. -/
theorem metric_cancellation_error_bound (D L delta c A B : ℝ)
    (hlog : |Real.log D-Real.log L-Real.log c|≤A)
    (hdelta : |delta-deltaProfile L|≤B) :
    |12*(-(1/2:ℝ)*Real.log D)-delta+(11/9:ℝ)*L+6*Real.log c|≤6*A+B := by
  have he : 12*(-(1/2:ℝ)*Real.log D)-delta+(11/9:ℝ)*L+6*Real.log c =
      -6*(Real.log D-Real.log L-Real.log c)-(delta-deltaProfile L) := by
    unfold deltaProfile
    ring
  rw [he]
  calc
    _ ≤ |-6*(Real.log D-Real.log L-Real.log c)|+|delta-deltaProfile L| := abs_sub _ _
    _ ≤ 6*A+B := by rw [abs_mul];norm_num; nlinarith

/-- Integer powers p^n approach infinity at the real place; their negative
logarithm is negative. This blocks using the complex t→0 profile there. -/
theorem integer_specialization_not_small (p : ℕ) (hp : 2≤p) (n : ℕ) (hn : 0<n) :
    1<(p:ℝ)^n ∧ -Real.log ((p:ℝ)^n)<0 := by
  have hp' : (1:ℝ)<p := by exact_mod_cast (by omega : 1<p)
  have hpow : (1:ℝ)<(p:ℝ)^n := one_lt_pow₀ hp' (ne_of_gt hn)
  exact ⟨hpow,neg_neg_of_pos (Real.log_pos hpow)⟩

end ArithCoh.Parshin.IterationFourteen
