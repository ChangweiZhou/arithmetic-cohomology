import RequestProject.Parshin.IterationSeventeen.PolynomialCenters

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace ArithCoh.Parshin.IterationSeventeen
open IterationFifteen HodgePatch

theorem near_signed_one_bounds {s x : ℂ} (hs : ‖s‖ = 1) (hsq : s^2 = 1)
    (hx : ‖x-s‖ ≤ 1/100) :
    ‖x‖ ≤ 101/100 ∧ ‖x+1‖ ≤ 201/100 ∧ ‖x^2-1‖ ≤ 201/10000 := by
  have hxn : ‖x‖ ≤ 101/100 := by
    have h := norm_le_insert s x
    rw [hs,norm_sub_rev] at h
    linarith
  have hx1 : ‖x+1‖ ≤ 201/100 := by
    have h := norm_add_le x (1:ℂ)
    norm_num at h
    linarith
  have hxs : ‖x+s‖ ≤ 201/100 := by
    have h := norm_add_le x s
    rw [hs] at h
    linarith
  refine ⟨hxn,hx1,?_⟩
  have he : x^2-1 = (x-s)*(x+s) := by rw [← hsq];ring
  rw [he,norm_mul]
  calc _ ≤ (1/100:ℝ)*(201/100) := by gcongr
       _ = _ := by norm_num

/-- Exact center majorant for the actual polynomial; cancellation of the
unperturbed part is proved algebraically, rather than assuming a zero. -/
theorem outer_center_bound {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {x : ℂ} (hx : ‖x‖≤101/100) (hx1 : ‖x+1‖≤201/100)
    (hx2 : ‖x^2-1‖≤201/10000) :
    ‖outerEquation (e:ℂ) x outerCenter‖ < 1/8 := by
  have hn : ‖(e:ℂ)‖=e := by simp [Complex.norm_real,abs_of_pos he]
  have hq : ‖outerCenter‖ ≤ 71/50 := outer_center_norm ▸ sqrt_two_bounds.2.le
  have heq : outerEquation (e:ℂ) x outerCenter =
      (x^2-1)^2-(e:ℂ)*x*outerCenter*(x+1)-
        (e:ℂ)^2*x*outerCenter^2+(e:ℂ)^4*outerCenter^4 := by
    unfold outerEquation
    rw [outer_center_square]
    ring
  rw [heq]
  calc
    _ ≤ ‖(x^2-1)^2-(e:ℂ)*x*outerCenter*(x+1)-(e:ℂ)^2*x*outerCenter^2‖+
        ‖(e:ℂ)^4*outerCenter^4‖ := norm_add_le _ _
    _ ≤ (‖(x^2-1)^2-(e:ℂ)*x*outerCenter*(x+1)‖+
        ‖(e:ℂ)^2*x*outerCenter^2‖)+‖(e:ℂ)^4*outerCenter^4‖ := by
      gcongr;exact norm_sub_le _ _
    _ ≤ ((‖(x^2-1)^2‖+‖(e:ℂ)*x*outerCenter*(x+1)‖)+
        ‖(e:ℂ)^2*x*outerCenter^2‖)+‖(e:ℂ)^4*outerCenter^4‖ := by
      gcongr;exact norm_sub_le _ _
    _ ≤ (201/10000:ℝ)^2+(1/100)*(101/100)*(71/50)*(201/100)+
        (1/100)^2*(101/100)*(71/50)^2+(1/100)^4*(71/50)^4 := by
      simp only [norm_mul,norm_pow,hn]
      gcongr
    _ < 1/8 := by norm_num

def outerLinearBound : ℝ :=
  2*(201/10000)*(71/50)+(1/100)*(101/100)*(201/100)+
    2*(1/100)^2*(101/100)*(71/50)+4*(1/100)^4*(71/50)^3
def outerQuadraticBound : ℝ := (101/100)^2+(1/100)^2*(101/100)+6*(1/100)^4*(71/50)^2

theorem outer_coefficient_bounds {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {x : ℂ} (hx : ‖x‖≤101/100) (hx1 : ‖x+1‖≤201/100)
    (hx2 : ‖x^2-1‖≤201/10000) :
    ‖(e:ℂ)^4‖ ≤ (1/100:ℝ)^4 ∧
    ‖4*(e:ℂ)^4*outerCenter‖ ≤ 4*(1/100:ℝ)^4*(71/50) ∧
    ‖x^2-(e:ℂ)^2*x+6*(e:ℂ)^4*outerCenter^2‖ ≤ outerQuadraticBound ∧
    ‖outerDerivative (e:ℂ) x outerCenter-2*outerCenter‖ ≤ outerLinearBound := by
  have hn : ‖(e:ℂ)‖=e := by simp [Complex.norm_real,abs_of_pos he]
  have hq : ‖outerCenter‖ ≤ 71/50 := outer_center_norm ▸ sqrt_two_bounds.2.le
  refine ⟨by simp only [norm_pow,hn];gcongr,?_,?_,?_⟩
  · simp only [norm_mul,norm_pow,Complex.norm_ofNat,hn]
    gcongr
  · unfold outerQuadraticBound
    calc
      _ ≤ ‖x^2-(e:ℂ)^2*x‖+‖6*(e:ℂ)^4*outerCenter^2‖ := norm_add_le _ _
      _ ≤ (‖x^2‖+‖(e:ℂ)^2*x‖)+‖6*(e:ℂ)^4*outerCenter^2‖ := by
        gcongr;exact norm_sub_le _ _
      _ ≤ _ := by simp only [norm_mul,norm_pow,Complex.norm_ofNat,hn];gcongr
  · have heq : outerDerivative (e:ℂ) x outerCenter-2*outerCenter =
        2*(x^2-1)*outerCenter-(e:ℂ)*x*(x+1)-2*(e:ℂ)^2*x*outerCenter+
          4*(e:ℂ)^4*outerCenter^3 := by unfold outerDerivative;ring
    rw [heq]
    unfold outerLinearBound
    calc
      _ ≤ ‖2*(x^2-1)*outerCenter-(e:ℂ)*x*(x+1)-2*(e:ℂ)^2*x*outerCenter‖+
          ‖4*(e:ℂ)^4*outerCenter^3‖ := norm_add_le _ _
      _ ≤ (‖2*(x^2-1)*outerCenter-(e:ℂ)*x*(x+1)‖+
          ‖2*(e:ℂ)^2*x*outerCenter‖)+‖4*(e:ℂ)^4*outerCenter^3‖ := by
        gcongr;exact norm_sub_le _ _
      _ ≤ ((‖2*(x^2-1)*outerCenter‖+‖(e:ℂ)*x*(x+1)‖)+
          ‖2*(e:ℂ)^2*x*outerCenter‖)+‖4*(e:ℂ)^4*outerCenter^3‖ := by
        gcongr;exact norm_sub_le _ _
      _ ≤ _ := by simp only [norm_mul,norm_pow,Complex.norm_ofNat,hn];gcongr

theorem outer_majorants {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {s x : ℂ} (hs : ‖s‖=1) (hsq : s^2=1) (hx : ‖x-s‖≤1/100) :
    ‖(e:ℂ)^4‖*(1/10:ℝ)^4+‖4*(e:ℂ)^4*outerCenter‖*(1/10)^3+
      ‖x^2-(e:ℂ)^2*x+6*(e:ℂ)^4*outerCenter^2‖*(1/10)^2+
      ‖outerDerivative (e:ℂ) x outerCenter-2*outerCenter‖*(1/10)+
      ‖outerEquation (e:ℂ) x outerCenter‖ < (1/10)*‖2*outerCenter‖ ∧
    4*‖(e:ℂ)^4‖*(1/10:ℝ)^3+3*‖4*(e:ℂ)^4*outerCenter‖*(1/10)^2+
      2*‖x^2-(e:ℂ)^2*x+6*(e:ℂ)^4*outerCenter^2‖*(1/10)+
      ‖outerDerivative (e:ℂ) x outerCenter-2*outerCenter‖ < 3/10 := by
  obtain ⟨hx0,hx1,hx2⟩ := near_signed_one_bounds hs hsq hx
  obtain ⟨ha,hb,hc,hd⟩ := outer_coefficient_bounds he heb hx0 hx1 hx2
  have hv := outer_center_bound he heb hx0 hx1 hx2
  have hm : (14:ℝ)/5 < ‖2*outerCenter‖ := by
    rw [norm_mul,Complex.norm_ofNat,outer_center_norm]
    linarith [sqrt_two_bounds.1]
  norm_num only [outerLinearBound,outerQuadraticBound] at ha hb hc hd
  constructor <;> nlinarith

/-- Unique actual outer zero, constructed from numerical coefficient
majorants by the kernel-checked Banach theorem. -/
theorem outer_unique_root {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {s x : ℂ} (hs : ‖s‖=1) (hsq : s^2=1) (hx : ‖x-s‖≤1/100) :
    ∃! z : ℂ, ‖z-outerCenter‖≤1/10 ∧ outerEquation (e:ℂ) x z=0 := by
  obtain ⟨hmap,hder⟩ := outer_majorants he heb hs hsq hx
  have hm : (14:ℝ)/5 < ‖2*outerCenter‖ := by
    rw [norm_mul,Complex.norm_ofNat,outer_center_norm]
    linarith [sqrt_two_bounds.1]
  have hm0 : 2*outerCenter≠0 := by intro hz;rw [hz,norm_zero] at hm;norm_num at hm
  have hbder : 4*‖(e:ℂ)^4‖*(1/10:ℝ)^3+3*‖4*(e:ℂ)^4*outerCenter‖*(1/10)^2+
      2*‖x^2-(e:ℂ)^2*x+6*(e:ℂ)^4*outerCenter^2‖*(1/10)+
      ‖outerDerivative (e:ℂ) x outerCenter-2*outerCenter‖ ≤ (3/28)*‖2*outerCenter‖ := by
    linarith
  obtain ⟨w,hw,huniq⟩ := quartic_contraction_root ((e:ℂ)^4) (4*(e:ℂ)^4*outerCenter)
    (x^2-(e:ℂ)^2*x+6*(e:ℂ)^4*outerCenter^2)
    (outerDerivative (e:ℂ) x outerCenter-2*outerCenter)
    (outerEquation (e:ℂ) x outerCenter) (2*outerCenter)
    (by norm_num) hm0 (3/28:NNReal) (by norm_num) hmap.le hbder
  refine ⟨outerCenter+w,⟨by simpa using hw.1,?_⟩,?_⟩
  · rw [outer_taylor];exact hw.2
  · intro z hz
    have heq : outerCenter+(z-outerCenter)=z := by ring
    have hwz := huniq (z-outerCenter) ⟨hz.1,by rw [← outer_taylor,heq];exact hz.2⟩
    linear_combination hwz

theorem outer_derivative_deviation {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {s x z : ℂ} (hs : ‖s‖=1) (hsq : s^2=1) (hx : ‖x-s‖≤1/100)
    (hz : ‖z-outerCenter‖≤1/10) :
    ‖outerDerivative (e:ℂ) x z-2*outerCenter‖ < 3/10 := by
  have hb := (outer_majorants he heb hs hsq hx).2
  have hd := quarticDerivative_norm_le ((e:ℂ)^4) (4*(e:ℂ)^4*outerCenter)
    (x^2-(e:ℂ)^2*x+6*(e:ℂ)^4*outerCenter^2)
    (outerDerivative (e:ℂ) x outerCenter-2*outerCenter)
    (z-outerCenter) (by norm_num) hz
  have heq : outerCenter+(z-outerCenter)=z := by ring
  have hTaylor := outer_derivative_taylor (e:ℂ) x outerCenter (z-outerCenter)
  rw [heq] at hTaylor
  have heq' : outerDerivative (e:ℂ) x z-2*outerCenter=
      quarticDerivative ((e:ℂ)^4) (4*(e:ℂ)^4*outerCenter)
        (x^2-(e:ℂ)^2*x+6*(e:ℂ)^4*outerCenter^2)
        (outerDerivative (e:ℂ) x outerCenter-2*outerCenter) (z-outerCenter) := by
    linear_combination hTaylor
  rw [heq']
  exact hd.trans_lt hb

theorem outer_derivative_lower {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {s x z : ℂ} (hs : ‖s‖=1) (hsq : s^2=1) (hx : ‖x-s‖≤1/100)
    (hz : ‖z-outerCenter‖≤1/10) : (5:ℝ)/2 < ‖outerDerivative (e:ℂ) x z‖ := by
  have hd := outer_derivative_deviation he heb hs hsq hx hz
  have hi := norm_le_insert (outerDerivative (e:ℂ) x z) (2*outerCenter)
  rw [norm_mul,Complex.norm_ofNat,outer_center_norm] at hi
  linarith [sqrt_two_bounds.1]

end ArithCoh.Parshin.IterationSeventeen
