import RequestProject.Parshin.DivisorCuspEscape.RelativeGain
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Budget
/-- Ordinary Noether, with its common genus normalization retained. -/
theorem ordinary_score (W h D delta c : ℝ) (hn : 12*h=W+D+delta-c) :
    W-3*(D+delta)=12*h-4*(D+delta)+c := by linarith

/-- A Hodge-height comparison and the separately realized boundary/delta
accounts imply both absolute leading expressions. No score bound is assumed. -/
theorem separate_scores (Ws Wt hs ht Ds Dt ds dt c H L ehS ehT eDS eDT edS edT : ℝ)
    (hNs : 12*hs=Ws+Ds+ds-c) (hNt : 12*ht=Wt+Dt+dt-c)
    (hhS : hs=H/3+ehS) (hhT : ht=H/3+ehT)
    (hDS : Ds=(2/3)*H-L/6+eDS) (hDT : Dt=(3/4)*H-L/24+eDT)
    (hdS : ds=(4/9)*L+edS) (hdT : dt=L/9+edT) :
    Ws-3*(Ds+ds)=(4/3)*H-(10/9)*L+(12*ehS-4*eDS-4*edS+c) ∧
    Wt-3*(Dt+dt)=H-(5/18)*L+(12*ehT-4*eDT-4*edT+c) := by
  constructor <;> linarith

theorem relative_recovery (H L : ℝ) :
    (H-(5/18)*L)-((4/3)*H-(10/9)*L)= -(1/3)*H+(5/6)*L := by ring

theorem exponent_two_slopes (H : ℝ) :
    (4/3)*H-(10/9)*(2*H)= -(8/9)*H ∧ H-(5/18)*(2*H)=(4/9)*H := by
  constructor <;> ring

theorem target_budget (T H L e C K : ℝ)
    (hT : T=H-(5/18)*L+e) (he : e ≤ C) (happrox : 2*H-K ≤ L) :
    T ≤ (4/9)*H+(C+(5/18)*K) := by linarith

/-- The retained absolute field cost has coefficient THREE in this note.
It is not the earlier differently normalized field variable with coefficient 3/4. -/
def score (T d : ℝ) : ℝ := T-3*d

theorem necessary_field_budget (T d H C : ℝ)
    (hT : T ≤ (4/9)*H+C) (hS : 0 ≤ score T d) :
    d ≤ (4/27)*H+C/3 := by unfold score at hS; linarith

theorem costed_gate (T d H L C3 O2 E : ℝ)
    (hT : T ≤ H-(5/18)*L+E)
    (hd : (2/3)*C3+O2/24 ≤ d) :
    score T d ≤ H-(5/18)*L-2*C3-O2/8+E := by unfold score; linarith

theorem exponent_two_gate (T d H L C3 O2 E K : ℝ)
    (hT : T ≤ H-(5/18)*L+E) (hd : (2/3)*C3+O2/24 ≤ d)
    (happrox : 2*H-K ≤ L) :
    score T d ≤ (4/9)*H-2*C3-O2/8+(E+(5/18)*K) := by
  have := costed_gate T d H L C3 O2 E hT hd
  linarith

theorem necessary_gate (T d H C3 O2 C : ℝ)
    (hgate : score T d ≤ (4/9)*H-2*C3-O2/8+C) (hS : 0 ≤ score T d) :
    2*C3+O2/8 ≤ (4/9)*H+C := by linarith

theorem compressed_cusp_gate (H C3 O2 C : ℝ) (hO : 0 ≤ O2)
    (hgate : 2*C3+O2/8 ≤ (4/9)*H+C) : C3 ≤ (2/9)*H+C/2 := by linarith

theorem squarepart_score (S H C3 O2 A2 E eB : ℝ)
    (hgate : S ≤ (4/9)*H-2*C3-O2/8+E)
    (hodd : 18*H-2*A2-eB ≤ O2) :
    S ≤ -(65/36)*H+A2/4-2*C3+(E+eB/8) := by linarith

theorem necessary_squarepart (S H C3 A2 E : ℝ)
    (hgate : S ≤ -(65/36)*H+A2/4-2*C3+E) (hS : 0 ≤ S) :
    (65/9)*H+8*C3-4*E ≤ A2 := by linarith

theorem even_fraction : (2:ℚ)*(65/9)/18=65/81 := by norm_num

/-- Positive relative gain is compatible with a negative retained target score. -/
theorem relative_gain_compatible_with_negative_score (gain : ℝ) :
    ∃ Ts Tt d : ℝ, Tt-Ts=gain ∧ score Tt d<0 := by
  exact ⟨-1-gain,-1,0,by ring,by norm_num [score]⟩
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Budget
