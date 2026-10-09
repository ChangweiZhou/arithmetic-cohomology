import RequestProject.Parshin.IterationSeventeen.OuterContraction
import RequestProject.Parshin.IterationSeventeen.InnerContraction
import RequestProject.Parshin.IterationSeventeen.HolomorphicGluing

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Set
namespace ArithCoh.Parshin.IterationSeventeen
open IterationFifteen HodgePatch

theorem quartic_root_interior (a b c d v m w : ℂ) {r : ℝ}
    (hr : 0≤r) (hm : m≠0) (hw : ‖w‖≤r)
    (hmap : ‖a‖*r^4+‖b‖*r^3+‖c‖*r^2+‖d‖*r+‖v‖ < r*‖m‖)
    (hzero : quarticEval a b c d v w+m*w=0) : ‖w‖<r := by
  have hb := quarticEval_norm_le a b c d v w hr hw
  have heq : quarticEval a b c d v w = -(m*w) := by linear_combination hzero
  rw [heq,norm_neg,norm_mul] at hb
  have hp := norm_pos_iff.mpr hm
  nlinarith

theorem outer_root_interior {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {s x z : ℂ} (hs : ‖s‖=1) (hsq : s^2=1) (hx : ‖x-s‖≤1/100)
    (hz : ‖z-outerCenter‖≤1/10) (hzero : outerEquation (e:ℂ) x z=0) :
    ‖z-outerCenter‖<1/10 := by
  have hm0 : 2*outerCenter≠0 := by
    have hp : (14:ℝ)/5 < ‖2*outerCenter‖ := by
      rw [norm_mul,Complex.norm_ofNat,outer_center_norm];linarith [sqrt_two_bounds.1]
    intro h;rw [h,norm_zero] at hp;norm_num at hp
  apply quartic_root_interior ((e:ℂ)^4) (4*(e:ℂ)^4*outerCenter)
    (x^2-(e:ℂ)^2*x+6*(e:ℂ)^4*outerCenter^2)
    (outerDerivative (e:ℂ) x outerCenter-2*outerCenter)
    (outerEquation (e:ℂ) x outerCenter) (2*outerCenter) (z-outerCenter)
    (by norm_num) hm0 hz (outer_majorants he heb hs hsq hx).1
  rw [← outer_taylor]
  simpa using hzero

theorem inner_root_interior {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {u z : ℂ} (hu : ‖u‖≤1/100) (hz : ‖z-innerCenter‖≤1/10)
    (hzero : innerEquation (e:ℂ) u z=0) : ‖z-innerCenter‖<1/10 := by
  have hm0 : 4*innerCenter^3≠0 := by
    have hp : ‖4*innerCenter^3‖=4 := by simp [norm_mul,norm_pow,inner_center_norm]
    intro h;rw [h,norm_zero] at hp;norm_num at hp
  apply quartic_root_interior 1 (4*innerCenter) (6*innerCenter^2+u^2-(e:ℂ)*u)
    (innerDerivative (e:ℂ) u innerCenter-4*innerCenter^3)
    (innerEquation (e:ℂ) u innerCenter) (4*innerCenter^3) (z-innerCenter)
    (by norm_num) hm0 hz (inner_majorants he heb hu).1
  rw [← inner_taylor]
  simpa using hzero

def outerBranch (e : ℝ) (he : 0<e) (heb : e≤1/100)
    (s : ℂ) (hs : ‖s‖=1) (hsq : s^2=1) (x : ℂ) : ℂ :=
  if hx : ‖x-s‖≤1/100 then (outer_unique_root he heb hs hsq hx).exists.choose
    else outerCenter

def innerBranch (e : ℝ) (he : 0<e) (heb : e≤1/100) (u : ℂ) : ℂ :=
  if hu : ‖u‖≤1/100 then (inner_unique_root he heb hu).exists.choose else innerCenter

theorem outer_branch_spec {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {s x : ℂ} (hs : ‖s‖=1) (hsq : s^2=1) (hx : ‖x-s‖≤1/100) :
    ‖outerBranch e he heb s hs hsq x-outerCenter‖<1/10 ∧
    outerEquation (e:ℂ) x (outerBranch e he heb s hs hsq x)=0 := by
  have h := (outer_unique_root he heb hs hsq hx).exists.choose_spec
  simp only [outerBranch,dif_pos hx]
  exact ⟨outer_root_interior he heb hs hsq hx h.1 h.2,h.2⟩

theorem inner_branch_spec {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {u : ℂ} (hu : ‖u‖≤1/100) :
    ‖innerBranch e he heb u-innerCenter‖<1/10 ∧
    innerEquation (e:ℂ) u (innerBranch e he heb u)=0 := by
  have h := (inner_unique_root he heb hu).exists.choose_spec
  simp only [innerBranch,dif_pos hu]
  exact ⟨inner_root_interior he heb hu h.1 h.2,h.2⟩

theorem outer_branch_unique {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {s x z : ℂ} (hs : ‖s‖=1) (hsq : s^2=1) (hx : ‖x-s‖≤1/100)
    (hz : ‖z-outerCenter‖≤1/10) (hzero : outerEquation (e:ℂ) x z=0) :
    z=outerBranch e he heb s hs hsq x := by
  obtain ⟨w,hw,huniq⟩ := outer_unique_root he heb hs hsq hx
  have hb := outer_branch_spec he heb hs hsq hx
  exact (huniq z ⟨hz,hzero⟩).trans (huniq _ ⟨hb.1.le,hb.2⟩).symm

theorem inner_branch_unique {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {u z : ℂ} (hu : ‖u‖≤1/100) (hz : ‖z-innerCenter‖≤1/10)
    (hzero : innerEquation (e:ℂ) u z=0) : z=innerBranch e he heb u := by
  obtain ⟨w,hw,huniq⟩ := inner_unique_root he heb hu
  have hb := inner_branch_spec he heb hu
  exact (huniq z ⟨hz,hzero⟩).trans (huniq _ ⟨hb.1.le,hb.2⟩).symm

theorem outer_branch_holomorphic {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {s : ℂ} (hs : ‖s‖=1) (hsq : s^2=1) :
    DifferentiableOn ℂ (outerBranch e he heb s hs hsq) (Metric.ball s (1/100)) := by
  intro x hx
  have hx' : ‖x-s‖<1/100 := by simpa only [Metric.mem_ball,dist_eq_norm] using hx
  have hb := outer_branch_spec he heb hs hsq hx'.le
  have hd := outer_derivative_lower he heb hs hsq hx'.le hb.1.le
  have hne : outerDerivative (e:ℂ) x (outerBranch e he heb s hs hsq x) ≠ 0 := by
    intro hz;rw [hz,norm_zero] at hd;norm_num at hd
  apply DifferentiableAt.differentiableWithinAt
  apply differentiable_selected_root (fun p => outerEquation (e:ℂ) p.1 p.2)
    (outerBranch e he heb s hs hsq) (Metric.ball s (1/100)) Metric.isOpen_ball
    outerCenter (1/10) x hx (by unfold outerEquation;fun_prop)
    (outerDerivative (e:ℂ) x (outerBranch e he heb s hs hsq x))
    (outer_hasDerivAt _ _ _) hne hb.1
  · intro a ha
    exact (outer_branch_spec he heb hs hsq (by
      exact (show ‖a-s‖<1/100 by
        simpa only [Metric.mem_ball,dist_eq_norm] using ha).le)).2
  · intro a ha z hz hzero
    apply outer_branch_unique he heb hs hsq ?_ hz hzero
    exact (show ‖a-s‖<1/100 by simpa only [Metric.mem_ball,dist_eq_norm] using ha).le

theorem inner_branch_holomorphic {e : ℝ} (he : 0<e) (heb : e≤1/100) :
    DifferentiableOn ℂ (innerBranch e he heb) (Metric.ball (0:ℂ) (1/100)) := by
  intro u hu
  have hu' : ‖u‖<1/100 := by simpa only [Metric.mem_ball,dist_zero_right] using hu
  have hb := inner_branch_spec he heb hu'.le
  have hd := inner_derivative_lower he heb hu'.le hb.1.le
  have hne : innerDerivative (e:ℂ) u (innerBranch e he heb u) ≠ 0 := by
    intro hz;rw [hz,norm_zero] at hd;norm_num at hd
  apply DifferentiableAt.differentiableWithinAt
  apply differentiable_selected_root (fun p => innerEquation (e:ℂ) p.1 p.2)
    (innerBranch e he heb) (Metric.ball (0:ℂ) (1/100)) Metric.isOpen_ball
    innerCenter (1/10) u hu (by unfold innerEquation;fun_prop)
    (innerDerivative (e:ℂ) u (innerBranch e he heb u))
    (inner_hasDerivAt _ _ _) hne hb.1
  · intro a ha
    exact (inner_branch_spec he heb
      (show ‖a‖<1/100 by simpa only [Metric.mem_ball,dist_zero_right] using ha).le).2
  · intro a ha z hz hzero
    apply inner_branch_unique he heb ?_ hz hzero
    exact (show ‖a‖<1/100 by simpa only [Metric.mem_ball,dist_zero_right] using ha).le

end ArithCoh.Parshin.IterationSeventeen
