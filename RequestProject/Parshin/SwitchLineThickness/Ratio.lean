import RequestProject.Parshin.SwitchLineThickness.Score
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.SwitchLineThickness.Ratio

def rho (T d : ℝ) : ℝ := 3*d/T

theorem score_sign (T d : ℝ) (hT : 0<T) :
    0<ArithCoh.Parshin.AbsoluteBudgetCorestriction.Budget.score T d ↔ rho T d<1 := by
  unfold rho ArithCoh.Parshin.AbsoluteBudgetCorestriction.Budget.score
  rw [div_lt_iff₀ hT]
  constructor <;> intro h <;> linarith

theorem best_one_step_lower (H T d f V sigma : ℝ) (hH : 0<H) (hT : 0<T)
    (hf : 1/4 ≤ f) (hV : 0 ≤ V) (hs : 0 ≤ sigma)
    (hTledger : T=Score.ordinary H 0 f V)
    (hd : (4+3*sigma)*H ≤ 3*d) : 6/5 ≤ rho T d := by
  have ht : T ≤ (10/3)*H := by
    unfold Score.ordinary at hTledger
    nlinarith [mul_nonneg (by linarith : 0 ≤ f-1/4) hH.le,mul_nonneg hV hH.le]
  unfold rho
  apply (le_div_iff₀ hT).mpr
  nlinarith [mul_nonneg hs hH.le]

theorem source_value (H : ℝ) (hH : H ≠ 0) : rho ((4/3)*H) ((4/3)*H)=3 := by
  unfold rho
  field_simp <;> ring

theorem one_step_value (H : ℝ) (hH : H ≠ 0) : rho ((10/3)*H) ((4/3)*H)=6/5 := by
  unfold rho
  field_simp <;> ring

theorem alpha_minus_one_value (H : ℝ) (hH : H ≠ 0) :
    rho H ((4/3+7/8)*H)=53/8 := by
  unfold rho
  field_simp <;> ring

/-- The given rho3 comparison is conditional on the stated normalization
T=4J/3 and D0=0; it does not identify a geometric J by itself. -/
theorem rho3_agreement (T J d : ℝ) (hJ : J ≠ 0) (hT : T=(4/3)*J) :
    rho T d=((9/4)*d)/J := by
  rw [hT]
  unfold rho
  field_simp <;> ring
theorem zero_split_critical (H : ℝ) (hH : H ≠ 0) : rho (4*H) ((4/3)*H)=1 := by
  unfold rho
  field_simp <;> ring

theorem alpha_minus_one_lower (H d : ℝ) (hH : 0<H)
    (hd : (4/3+7/8)*H ≤ d) : 53/8 ≤ rho H d := by
  unfold rho
  apply (le_div_iff₀ hH).mpr
  linarith
end ArithCoh.Parshin.SwitchLineThickness.Ratio
