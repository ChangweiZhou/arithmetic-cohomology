import RequestProject.Parshin.IterationTwentySix.OddEpsilon

/-! Exact constant term of the actual logarithmic odd boundary expression.
Identifying it with the stable arithmetic boundary is still separate. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentySeven
open IterationTwentyOne IterationTwentySix

def oddBoundaryConstant : ℝ := 4*Real.log 3-3*Real.log 2

theorem odd_boundary_explicit_remainder {N : ℝ} (hN : 3≤N) :
    |oddBoundaryExpression N-26*Real.log N-oddBoundaryConstant| ≤ 25/N^2 := by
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
  have hr : (6:ℝ)*((18/7)/N^2)+((9/8)/N^2)+4*((18/25)/N^2)+
      2*((18/7)/N^2) ≤ 25/N^2 := by
    field_simp
    nlinarith
  unfold oddBoundaryExpression oddBoundaryConstant
  apply abs_le.mpr
  constructor <;> linarith

/-- The exact constant term is proved as a genuine limit, stronger than a
slope estimate or numerical sampling of the logarithmic formula. -/
theorem odd_boundary_constant_limit :
    Filter.Tendsto (fun N : ℝ => oddBoundaryExpression N-26*Real.log N)
      Filter.atTop (nhds oddBoundaryConstant) := by
  have hu : ∀ᶠ N : ℝ in Filter.atTop,
      |oddBoundaryExpression N-26*Real.log N-oddBoundaryConstant| ≤ 25/N^2 := by
    filter_upwards [Filter.eventually_ge_atTop (3:ℝ)] with N hN
    exact odd_boundary_explicit_remainder hN
  have hz : Filter.Tendsto (fun N : ℝ => 25/N^2) Filter.atTop (nhds (0:ℝ)) :=
    (Filter.tendsto_pow_atTop (by decide : (2:ℕ)≠0)).const_div_atTop 25
  have ha := squeeze_zero' (Filter.Eventually.of_forall (fun N : ℝ => abs_nonneg
      (oddBoundaryExpression N-26*Real.log N-oddBoundaryConstant))) hu hz
  have h : Filter.Tendsto (fun N : ℝ => oddBoundaryExpression N-26*Real.log N-oddBoundaryConstant)
      Filter.atTop (nhds (0:ℝ)) := (tendsto_zero_iff_abs_tendsto_zero _).mpr ha
  have ht := h.add_const oddBoundaryConstant
  simpa only [sub_add_cancel,zero_add] using ht


theorem odd_boundary_at_three :
    oddBoundaryExpression 3=6*Real.log 7+8*Real.log 5+2*Real.log 11 := by
  norm_num [oddBoundaryExpression]
  rw [show (25:ℝ)=5^2 by norm_num,Real.log_pow]
  ring

end ArithCoh.Parshin.IterationTwentySeven
