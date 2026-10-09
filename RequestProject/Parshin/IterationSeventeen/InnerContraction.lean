import RequestProject.Parshin.IterationSeventeen.PolynomialCenters

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace ArithCoh.Parshin.IterationSeventeen
open IterationFifteen HodgePatch

theorem inner_center_bound {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {u : ℂ} (hu : ‖u‖≤1/100) :
    ‖innerEquation (e:ℂ) u innerCenter‖ < 1/3000 := by
  have hn : ‖(e:ℂ)‖=e := by simp [Complex.norm_real,abs_of_pos he]
  have hq : ‖innerCenter+1‖≤2 := by
    have h := norm_add_le innerCenter (1:ℂ)
    norm_num only [inner_center_norm,norm_one] at h
    exact h
  have heq : innerEquation (e:ℂ) u innerCenter =
      u^2*innerCenter^2-(e:ℂ)*u*innerCenter*(innerCenter+1)-
        (e:ℂ)^2*u^2*innerCenter+(e:ℂ)^4*u^4 := by
    unfold innerEquation
    rw [inner_center_power]
    ring
  rw [heq]
  calc
    _ ≤ ‖u^2*innerCenter^2-(e:ℂ)*u*innerCenter*(innerCenter+1)-
        (e:ℂ)^2*u^2*innerCenter‖+‖(e:ℂ)^4*u^4‖ := norm_add_le _ _
    _ ≤ (‖u^2*innerCenter^2-(e:ℂ)*u*innerCenter*(innerCenter+1)‖+
        ‖(e:ℂ)^2*u^2*innerCenter‖)+‖(e:ℂ)^4*u^4‖ := by
      gcongr;exact norm_sub_le _ _
    _ ≤ ((‖u^2*innerCenter^2‖+‖(e:ℂ)*u*innerCenter*(innerCenter+1)‖)+
        ‖(e:ℂ)^2*u^2*innerCenter‖)+‖(e:ℂ)^4*u^4‖ := by
      gcongr;exact norm_sub_le _ _
    _ ≤ (1/100:ℝ)^2+(1/100)*(1/100)*1*2+
        (1/100)^2*(1/100)^2*1+(1/100)^4*(1/100)^4 := by
      simp only [norm_mul,norm_pow,hn,inner_center_norm,one_pow,mul_one]
      gcongr
    _ < 1/3000 := by norm_num

def innerQuadraticBound : ℝ := 6+(1/100)^2+(1/100)*(1/100)
def innerLinearBound : ℝ := 2*(1/100)^2+(1/100)*(1/100)*3+(1/100)^2*(1/100)^2

theorem inner_coefficient_bounds {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {u : ℂ} (hu : ‖u‖≤1/100) :
    ‖6*innerCenter^2+u^2-(e:ℂ)*u‖ ≤ innerQuadraticBound ∧
    ‖innerDerivative (e:ℂ) u innerCenter-4*innerCenter^3‖ ≤ innerLinearBound := by
  have hn : ‖(e:ℂ)‖=e := by simp [Complex.norm_real,abs_of_pos he]
  have hq : ‖2*innerCenter+1‖≤3 := by
    have h := norm_add_le (2*innerCenter) (1:ℂ)
    norm_num only [norm_mul,inner_center_norm,Complex.norm_ofNat,norm_one] at h
    exact h
  constructor
  · unfold innerQuadraticBound
    calc
      _ ≤ ‖6*innerCenter^2+u^2‖+‖(e:ℂ)*u‖ := norm_sub_le _ _
      _ ≤ (‖6*innerCenter^2‖+‖u^2‖)+‖(e:ℂ)*u‖ := by
        gcongr;exact norm_add_le _ _
      _ ≤ _ := by
        simp only [norm_mul,norm_pow,Complex.norm_ofNat,inner_center_norm,hn,one_pow,mul_one]
        gcongr
  · have heq : innerDerivative (e:ℂ) u innerCenter-4*innerCenter^3 =
        2*u^2*innerCenter-(e:ℂ)*u*(2*innerCenter+1)-(e:ℂ)^2*u^2 := by
      unfold innerDerivative;ring
    rw [heq]
    unfold innerLinearBound
    calc
      _ ≤ ‖2*u^2*innerCenter-(e:ℂ)*u*(2*innerCenter+1)‖+‖(e:ℂ)^2*u^2‖ := norm_sub_le _ _
      _ ≤ (‖2*u^2*innerCenter‖+‖(e:ℂ)*u*(2*innerCenter+1)‖)+‖(e:ℂ)^2*u^2‖ := by
        gcongr;exact norm_sub_le _ _
      _ ≤ _ := by
        simp only [norm_mul,norm_pow,Complex.norm_ofNat,inner_center_norm,hn,one_pow,mul_one]
        gcongr

theorem inner_majorants {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {u : ℂ} (hu : ‖u‖≤1/100) :
    ‖(1:ℂ)‖*(1/10:ℝ)^4+‖4*innerCenter‖*(1/10)^3+
      ‖6*innerCenter^2+u^2-(e:ℂ)*u‖*(1/10)^2+
      ‖innerDerivative (e:ℂ) u innerCenter-4*innerCenter^3‖*(1/10)+
      ‖innerEquation (e:ℂ) u innerCenter‖ < (1/10)*‖4*innerCenter^3‖ ∧
    4*‖(1:ℂ)‖*(1/10:ℝ)^3+3*‖4*innerCenter‖*(1/10)^2+
      2*‖6*innerCenter^2+u^2-(e:ℂ)*u‖*(1/10)+
      ‖innerDerivative (e:ℂ) u innerCenter-4*innerCenter^3‖ < 3/2 := by
  obtain ⟨hc,hd⟩ := inner_coefficient_bounds he heb hu
  have hv := inner_center_bound he heb hu
  simp only [norm_one,norm_mul,norm_pow,Complex.norm_ofNat,inner_center_norm]
  norm_num only [innerLinearBound,innerQuadraticBound] at hc hd
  constructor <;> nlinarith

theorem inner_unique_root {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {u : ℂ} (hu : ‖u‖≤1/100) :
    ∃! z : ℂ, ‖z-innerCenter‖≤1/10 ∧ innerEquation (e:ℂ) u z=0 := by
  obtain ⟨hmap,hder⟩ := inner_majorants he heb hu
  have hm : ‖4*innerCenter^3‖=4 := by simp [norm_mul,norm_pow,inner_center_norm]
  have hm0 : 4*innerCenter^3≠0 := by intro hz;rw [hz,norm_zero] at hm;norm_num at hm
  have hbder : 4*‖(1:ℂ)‖*(1/10:ℝ)^3+3*‖4*innerCenter‖*(1/10)^2+
      2*‖6*innerCenter^2+u^2-(e:ℂ)*u‖*(1/10)+
      ‖innerDerivative (e:ℂ) u innerCenter-4*innerCenter^3‖ ≤ (3/8)*‖4*innerCenter^3‖ := by
    rw [hm];linarith
  obtain ⟨w,hw,huniq⟩ := quartic_contraction_root 1 (4*innerCenter)
    (6*innerCenter^2+u^2-(e:ℂ)*u)
    (innerDerivative (e:ℂ) u innerCenter-4*innerCenter^3)
    (innerEquation (e:ℂ) u innerCenter) (4*innerCenter^3)
    (by norm_num) hm0 (3/8:NNReal) (by norm_num) hmap.le hbder
  refine ⟨innerCenter+w,⟨by simpa using hw.1,?_⟩,?_⟩
  · rw [inner_taylor];exact hw.2
  · intro z hz
    have heq : innerCenter+(z-innerCenter)=z := by ring
    have hwz := huniq (z-innerCenter) ⟨hz.1,by rw [← inner_taylor,heq];exact hz.2⟩
    linear_combination hwz

theorem inner_derivative_deviation {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {u z : ℂ} (hu : ‖u‖≤1/100) (hz : ‖z-innerCenter‖≤1/10) :
    ‖innerDerivative (e:ℂ) u z-4*innerCenter^3‖ < 3/2 := by
  have hb := (inner_majorants he heb hu).2
  have hd := quarticDerivative_norm_le 1 (4*innerCenter)
    (6*innerCenter^2+u^2-(e:ℂ)*u)
    (innerDerivative (e:ℂ) u innerCenter-4*innerCenter^3)
    (z-innerCenter) (by norm_num) hz
  have heq : innerCenter+(z-innerCenter)=z := by ring
  have hTaylor := inner_derivative_taylor (e:ℂ) u innerCenter (z-innerCenter)
  rw [heq] at hTaylor
  have heq' : innerDerivative (e:ℂ) u z-4*innerCenter^3=
      quarticDerivative 1 (4*innerCenter) (6*innerCenter^2+u^2-(e:ℂ)*u)
        (innerDerivative (e:ℂ) u innerCenter-4*innerCenter^3) (z-innerCenter) := by
    linear_combination hTaylor
  rw [heq']
  exact hd.trans_lt hb

theorem inner_derivative_lower {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {u z : ℂ} (hu : ‖u‖≤1/100) (hz : ‖z-innerCenter‖≤1/10) :
    (5:ℝ)/2 < ‖innerDerivative (e:ℂ) u z‖ := by
  have hd := inner_derivative_deviation he heb hu hz
  have hi := norm_le_insert (innerDerivative (e:ℂ) u z) (4*innerCenter^3)
  rw [norm_mul,norm_pow,Complex.norm_ofNat,inner_center_norm] at hi
  norm_num at hi
  linarith

end ArithCoh.Parshin.IterationSeventeen
