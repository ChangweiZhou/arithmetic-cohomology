import RequestProject.Parshin.IterationThirtyOne.Radical

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyOne

/-- Full factor multiplicities, as opposed to distinct-prime radical cost.
Identifying it with stable boundary still requires node-chart geometry. -/
def factorThickness (s : ℕ) : ℝ :=
  6*Real.log (2*s^2-1:ℕ) + Real.log (s^2-1:ℕ) +
  4*Real.log (2*s^2-3:ℕ) + 2*Real.log (1+2*s^2:ℕ)

theorem log_factor_lower {s n : ℕ} (hs : 0<s) (hn : s^2 ≤ 2*n) :
    2*Real.log s-Real.log 2 ≤ Real.log n := by
  have sp : 0<(s:ℝ) := by exact_mod_cast hs
  have bound : (s:ℝ)^2/2 ≤ (n:ℝ) := by
    have h : (s:ℝ)^2 ≤ 2*(n:ℝ) := by exact_mod_cast hn
    linarith
  have hlog := Real.log_le_log (by positivity : 0<(s:ℝ)^2/2) bound
  rw [Real.log_div (pow_ne_zero 2 sp.ne') (by norm_num),Real.log_pow] at hlog
  norm_num at hlog
  linarith

theorem factorThickness_bounds (s : ℕ) (hs : 5 ≤ s) :
    26*Real.log s-13*Real.log 2 ≤ factorThickness s ∧
    factorThickness s ≤ 26*Real.log s+13*Real.log 3 := by
  have sp : 0<s := by omega
  have sq : 25 ≤ s^2 := by nlinarith
  have l1 := log_factor_lower sp (show s^2 ≤ 2*(2*s^2-1) by omega)
  have l2 := log_factor_lower sp (show s^2 ≤ 2*(s^2-1) by omega)
  have l3 := log_factor_lower sp (show s^2 ≤ 2*(2*s^2-3) by omega)
  have l4 := log_factor_lower sp (show s^2 ≤ 2*(1+2*s^2) by omega)
  have pos : 0<(s:ℝ) := by exact_mod_cast sp
  have upper : ∀ n : ℕ, n ≤ 3*s^2 → n≠0 →
      Real.log n ≤ Real.log 3+2*Real.log s := by
    intro n hn hne
    have h := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hne)
      (show (n:ℝ) ≤ 3*(s:ℝ)^2 by exact_mod_cast hn)
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 pos.ne'),Real.log_pow] at h
    norm_num at h
    exact h
  have u1 := upper (2*s^2-1) (by omega) (by omega)
  have u2 := upper (s^2-1) (by omega) (by omega)
  have u3 := upper (2*s^2-3) (by omega) (by omega)
  have u4 := upper (1+2*s^2) (by omega) (by omega)
  unfold factorThickness
  constructor <;> linarith

/-- The guaranteed gap compares an upper radical bound with a lower thickness
bound. It does not lower-bound the radical, or identify a conductor. -/
theorem pell_thickness_radical_gap (q s t : ℕ) (hs : 5 ≤ s)
    (hp : t^2+1=2*s^2) :
    6*Real.log s-19*Real.log 2-7*Real.log 3 ≤
      factorThickness s-reducedCost q s := by
  have ht := (factorThickness_bounds s hs).1
  have hr := pell_reducedCost_bound q s t hs hp
  linarith

end ArithCoh.Parshin.IterationThirtyOne
