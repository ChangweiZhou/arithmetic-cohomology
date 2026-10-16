import RequestProject.Parshin.AbsoluteBudgetCorestriction.AbsoluteBudget
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.SwitchLineThickness.Score
open ArithCoh.Parshin.AbsoluteBudgetCorestriction

def ordinary (H ell f V : ℝ) : ℝ := (4-(8/3)*f-4*V)*H-(10/9)*f*ell
def bound (H ell E f V sigma : ℝ) : ℝ :=
  -(8/3)*f*H+(1-(10/9)*f)*ell+2*E-4*V*H-3*sigma*H

/-- The normalization is the ordinary Noether identity and THREE times
normalized field discriminant, as in the latest absolute-budget package. -/
theorem ordinary_from_ledgers (W h D delta c H ell f V eh eD ed : ℝ)
    (hN : 12*h=W+D+delta-c) (hh : h=H/3+eh)
    (hD : D=(f/6)*(4*H-ell)+V*H+eD)
    (hd : delta=(4*f/9)*ell+ed) :
    W-3*(D+delta)=ordinary H ell f V+(12*eh-4*eD-4*ed+c) := by
  rw [Budget.ordinary_score W h D delta c hN,hh,hD,hd]
  unfold ordinary
  ring

/-- The proposed formula is an upper bound. A lower different bound has
exactly this direction after subtraction from the ordinary score. -/
theorem thickness_gate (T d H ell E f V sigma error fieldError : ℝ)
    (hT : T ≤ ordinary H ell f V+error)
    (hd : 4*H-ell-2*E+3*sigma*H-fieldError ≤ 3*d) :
    Budget.score T d ≤ bound H ell E f V sigma+error+fieldError := by
  unfold Budget.score ordinary bound at *
  linarith

theorem exact_defect (T d H ell E f V sigma error defect : ℝ)
    (hT : T=ordinary H ell f V+error)
    (hd : 3*d=4*H-ell-2*E+3*sigma*H+defect) :
    Budget.score T d=bound H ell E f V sigma+error-defect := by
  unfold Budget.score ordinary bound at *
  linarith

theorem source_calibration (H ell : ℝ) :
    ordinary H ell 1 0=(4/3)*H-(10/9)*ell := by unfold ordinary; ring

theorem target_calibration (H ell : ℝ) :
    ordinary H ell (1/4) (7/12)=H-(5/18)*ell := by unfold ordinary; ring

theorem source_retained_bound (H ell E : ℝ) :
    bound H ell E 1 0 0= -(8/3)*H-ell/9+2*E := by unfold bound; ring

theorem alpha_minus_one_bound (H ell E : ℝ) :
    bound H ell E (1/4) (7/12) (7/8)= -(45/8)*H+(13/18)*ell+2*E := by
  unfold bound
  ring

theorem quarter_gate (H ell E f V sigma : ℝ) (hH : 0 ≤ H)
    (hell : 0 ≤ ell) (hf : 1/4 ≤ f) (hV : 0 ≤ V) (hs : 0 ≤ sigma) :
    bound H ell E f V sigma ≤ -(2/3)*H+(13/18)*ell+2*E := by
  unfold bound
  nlinarith [mul_nonneg (by linarith : 0 ≤ f-1/4) hH,
    mul_nonneg (by linarith : 0 ≤ f-1/4) hell,mul_nonneg hV hH,mul_nonneg hs hH]

theorem zero_split_bound (H ell E : ℝ) : bound H ell E 0 0 0=ell+2*E := by
  unfold bound
  ring

end ArithCoh.Parshin.SwitchLineThickness.Score
