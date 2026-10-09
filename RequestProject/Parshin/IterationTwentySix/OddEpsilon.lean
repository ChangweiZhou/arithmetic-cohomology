import RequestProject.Parshin.IterationTwentyFour.LogStability
import RequestProject.Parshin.IterationTwentyOne.BoundaryGrowth

/-! Actual real odd-epsilon expression, with an explicit O(N^-2) error.
Identification with stable arithmetic fibres and the prime-two contribution
is separate; the polynomial equation does not supply those premises. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.IterationTwentySix

def oddEpsilonExpression (N : ℝ) : ℝ :=
  (11/6)*Real.log (N^2-2)+(2/9)*Real.log ((N^2-1)/8)+
    Real.log (3*N^2-2)+(4/9)*Real.log (N^2+2)

def oddEpsilonConstant : ℝ := Real.log 3-(2/3)*Real.log 2

theorem scalar_log_perturbation {x m C : ℝ} (hC : 0 ≤ C) (hm : C < m)
    (hx : |x-m| ≤ C) : |Real.log x-Real.log m| ≤ C/(m-C) := by
  have hn : ({{()} } : Finset (Finset Unit)).Nonempty := by simp
  have hr : ∀ S ∈ ({{()} } : Finset (Finset Unit)), S.card=1 := by
    intro S hS; simp only [Finset.mem_singleton] at hS; subst S; simp
  have h := ArithCoh.Parshin.IterationTwentyFour.log_packet_unit_perturbation hn 1 hr
    (l:=fun _ => m) (k:=fun _ => x) hC hm (fun _ => le_refl m) (fun _ => hx)
  simpa [ArithCoh.Parshin.IterationTwentyFour.packet] using h

theorem odd_epsilon_explicit_remainder {N : ℝ} (hN : 3≤N) :
    |oddEpsilonExpression N-7*Real.log N-oddEpsilonConstant| ≤ 9/N^2 := by
  have hp : 0<N := by linarith
  have hs : 9≤N^2 := by nlinarith
  have hspos : 0<N^2 := pow_pos hp 2
  have h1 := scalar_log_perturbation (x:=N^2-2) (m:=N^2) (C:=2)
    (by norm_num) (by linarith) (by simp)
  have h2 := scalar_log_perturbation (x:=(N^2-1)/8) (m:=N^2/8) (C:=1/8)
    (by norm_num) (by linarith) (by rw [show (N^2-1)/8-N^2/8= -(1/8:ℝ) by ring]; norm_num)
  have h3 := scalar_log_perturbation (x:=3*N^2-2) (m:=3*N^2) (C:=2)
    (by norm_num) (by linarith) (by simp)
  have h4 := scalar_log_perturbation (x:=N^2+2) (m:=N^2) (C:=2)
    (by norm_num) (by linarith) (by simp)
  have h8 : Real.log 8=3*Real.log 2 := by
    have h := Real.log_pow (2:ℝ) 3
    norm_num at h
    exact h
  rw [Real.log_pow] at h1 h4
  rw [Real.log_div hspos.ne' (by norm_num),Real.log_pow,h8] at h2
  rw [Real.log_mul (by norm_num) hspos.ne',Real.log_pow] at h3
  have hbound1 : 2/(N^2-2) ≤ (18/7)/N^2 := by
    apply (div_le_div_iff₀ (by linarith) hspos).mpr
    nlinarith
  have hbound2 : (1/8:ℝ)/(N^2/8-1/8) ≤ (9/8)/N^2 := by
    apply (div_le_div_iff₀ (by linarith) hspos).mpr
    nlinarith
  have hbound3 : 2/(3*N^2-2) ≤ (18/25)/N^2 := by
    apply (div_le_div_iff₀ (by linarith) hspos).mpr
    nlinarith
  obtain ⟨h11,h12⟩ := abs_le.mp h1
  obtain ⟨h21,h22⟩ := abs_le.mp h2
  obtain ⟨h31,h32⟩ := abs_le.mp h3
  obtain ⟨h41,h42⟩ := abs_le.mp h4
  have hr : (11/6:ℝ)*((18/7)/N^2)+(2/9)*((9/8)/N^2)+((18/25)/N^2)+
      (4/9)*((18/7)/N^2) ≤ 9/N^2 := by
    field_simp
    nlinarith
  unfold oddEpsilonExpression oddEpsilonConstant
  apply abs_le.mpr
  constructor <;> linarith

/-- The exact constant term is proved as a genuine limit, stronger than a
slope estimate or numerical sampling of the logarithmic formula. -/
theorem odd_epsilon_constant_limit :
    Filter.Tendsto (fun N : ℝ => oddEpsilonExpression N-7*Real.log N)
      Filter.atTop (nhds oddEpsilonConstant) := by
  have hu : ∀ᶠ N : ℝ in Filter.atTop,
      |oddEpsilonExpression N-7*Real.log N-oddEpsilonConstant| ≤ 9/N^2 := by
    filter_upwards [Filter.eventually_ge_atTop (3:ℝ)] with N hN
    exact odd_epsilon_explicit_remainder hN
  have hz : Filter.Tendsto (fun N : ℝ => 9/N^2) Filter.atTop (nhds (0:ℝ)) :=
    (Filter.tendsto_pow_atTop (by decide : (2:ℕ)≠0)).const_div_atTop 9
  have ha := squeeze_zero' (Filter.Eventually.of_forall (fun N : ℝ => abs_nonneg
      (oddEpsilonExpression N-7*Real.log N-oddEpsilonConstant))) hu hz
  have h : Filter.Tendsto (fun N : ℝ => oddEpsilonExpression N-7*Real.log N-oddEpsilonConstant)
      Filter.atTop (nhds (0:ℝ)) := (tendsto_zero_iff_abs_tendsto_zero _).mpr ha
  have ht := h.add_const oddEpsilonConstant
  simpa only [sub_add_cancel,zero_add] using ht

/-- Bounded prime-two correction only gives O(1), not convergence of the
constant term. The stable-model identification and this correction remain
explicit hypotheses. -/
theorem full_epsilon_growth_from_odd {N E Eodd Etwo Ctwo : ℝ} (hN : 3≤N)
    (hOdd : Eodd=oddEpsilonExpression N) (hSplit : E=Eodd+Etwo)
    (hTwo : |Etwo|≤Ctwo) :
    |E-7*Real.log N|≤9/N^2+|oddEpsilonConstant|+Ctwo := by
  have h := odd_epsilon_explicit_remainder hN
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨hc1,hc2⟩ := abs_le.mp (le_refl |oddEpsilonConstant|)
  obtain ⟨ht1,ht2⟩ := abs_le.mp hTwo
  rw [hSplit,hOdd]
  apply abs_le.mpr
  constructor <;> linarith

end ArithCoh.Parshin.IterationTwentySix
