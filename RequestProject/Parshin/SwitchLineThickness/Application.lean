import RequestProject.Parshin.SwitchLineThickness.OrbitTheorem
import RequestProject.Parshin.SwitchLineThickness.Ratio
import RequestProject.Parshin.SwitchLineThickness.LogarithmicPayoff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Application

/-- A transfer to the genus-three family still requires the monodromy and
split/separating-thickness identification. The finite model is not silently
asserted to be the family's actual J[2]. -/
theorem one_step_score_gate (c : Model.Config) (hc : Model.product c=Model.infinity)
    (x : Model.Kernel) (i : Fin 4) (T d H ell E V sigma error fieldError : ℝ)
    (hH : 0 ≤ H) (hell : 0 ≤ ell) (hV : 0 ≤ V) (hs : 0 ≤ sigma)
    (hT : T ≤ Score.ordinary H ell (Model.fraction c x i) V+error)
    (hd : 4*H-ell-2*E+3*sigma*H-fieldError ≤ 3*d) :
    ArithCoh.Parshin.AbsoluteBudgetCorestriction.Budget.score T d ≤
      -(2/3)*H+(13/18)*ell+2*E+error+fieldError := by
  have hgate := Score.thickness_gate T d H ell E (Model.fraction c x i) V sigma error fieldError hT hd
  have hq := Score.quarter_gate H ell E (Model.fraction c x i) V sigma hH hell
    (Model.quarter_fraction c hc x i) hV hs
  linarith

theorem best_case_rho (c : Model.Config) (hc : Model.product c=Model.infinity)
    (x : Model.Kernel) (i : Fin 4) (H T d V sigma : ℝ)
    (hH : 0<H) (hT : 0<T) (hV : 0 ≤ V) (hs : 0 ≤ sigma)
    (hTledger : T=Score.ordinary H 0 (Model.fraction c x i) V)
    (hd : (4+3*sigma)*H ≤ 3*d) : 6/5 ≤ Ratio.rho T d :=
  Ratio.best_one_step_lower H T d _ V sigma hH hT (Model.quarter_fraction c hc x i) hV hs hTledger hd
end ArithCoh.Parshin.SwitchLineThickness.Application
