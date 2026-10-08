import RequestProject.Parshin.IterationThirteen.TransverseNode
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ArithCoh.Parshin.IterationFourteen
open IterationThirteen
instance : Fact (Nat.Prime 61) := ⟨by decide⟩
variable {R : Type*} [CommRing R]

def critical61G1 (x y : R) : R := y-27*x^2+20*x-11
def critical61G2 (x : R) : R := x^3-22*x^2+7*x-29

def certificate1A (x y : R) : R := (-11) + (-25) * y + 25 * y^2 + 6 * x + 12 * x * y + 29 * x^2
def certificate1B (x y : R) : R := (-26) + (-10) * y + 15 * y^2 + 5 * x + (-12) * x * y + 9 * x * y^2 + 29 * x^2 + (-3) * x^2 * y + 8 * x^3
def certificate1C (x y : R) : R := (-14) + (-24) * y + (-9) * y^2 + 9 * y^3 + 9 * x + 20 * x * y + (-3) * x * y^2 + 9 * x^2 + 8 * x^2 * y
def certificate1Error (x y : R) : R := 1 * y^2 + (-1) * y^3 + (-2) * y^4 + (-1) * y^5 + 1 * y^6 + 2 * x * y + (-4) * x * y^2 + (-2) * x * y^3 + 4 * x * y^4 + 1 * x^2 + (-4) * x^2 * y + (-6) * x^2 * y^2 + (-8) * x^2 * y^3 + 8 * x^2 * y^4 + (-2) * x^3 + (-1) * x^3 * y + 12 * x^3 * y^2 + 8 * x^4 * y^2 + 2 * x^5 + 1 * x^6

theorem critical61_certificate1 (x y : R) :
    certificate1A x y*smoothing 7 x y 1+
      certificate1B x y*smoothingDx 7 x y 1+
      certificate1C x y*smoothingDy 7 x y 1 =
      critical61G1 x y+61*certificate1Error x y := by
  unfold certificate1A certificate1B certificate1C certificate1Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy critical61G1
  ring

def certificate2A (x y : R) : R := (-29) + 2 * y + (-4) * y^2 + (-6) * x + 18 * x * y + 13 * x^2
def certificate2B (x y : R) : R := 2 + (-6) * y + 15 * y^2 + (-3) * x + 18 * x * y + 1 * x * y^2 + (-29) * x^2 + 26 * x^2 * y + 12 * x^3
def certificate2C (x y : R) : R := (-13) + 11 * y + 30 * y^2 + 1 * y^3 + (-13) * x + 25 * x * y + 26 * x * y^2 + 20 * x^2 + 12 * x^2 * y
def certificate2Error (x y : R) : R := (-1) * y^3 + 2 * y^5 + 1 * x * y + (-4) * x * y^3 + 5 * x * y^4 + 2 * x * y^5 + 1 * x^2 + (-2) * x^2 * y + (-4) * x^2 * y^2 + 11 * x^2 * y^3 + 1 * x^2 * y^4 + (-4) * x^3 * y + (-3) * x^3 * y^2 + 14 * x^3 * y^3 + (-1) * x^4 + 5 * x^4 * y + 7 * x^4 * y^2 + (-2) * x^5 + 2 * x^5 * y + 1 * x^6

theorem critical61_certificate2 (x y : R) :
    certificate2A x y*smoothing 7 x y 1+
      certificate2B x y*smoothingDx 7 x y 1+
      certificate2C x y*smoothingDy 7 x y 1 =
      critical61G2 x+61*certificate2Error x y := by
  unfold certificate2A certificate2B certificate2C certificate2Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy critical61G2
  ring

theorem critical61_factor (x : R) :
    critical61G2 x=(x-10)*(x-30)*(x-43)+61*(x^2-33*x+211) := by
  unfold critical61G2
  ring

theorem critical61_classification {K : Type*} [Field K] [CharP K 61]
    {x y : K} (hf : smoothing 7 x y 1=0)
    (hx : smoothingDx 7 x y 1=0) (hy : smoothingDy 7 x y 1=0) :
    (x=10 ∧ y=10) ∨ (x=30 ∧ y=43) ∨ (x=43 ∧ y=30) := by
  have h61 : (61:K)=0 := CharP.cast_eq_zero K 61
  have h1 := critical61_certificate1 x y
  have h2 := critical61_certificate2 x y
  rw [hf,hx,hy,h61] at h1 h2
  have hg1 : critical61G1 x y=0 := by simpa using h1.symm
  have hg2 : critical61G2 x=0 := by simpa using h2.symm
  rw [critical61_factor,h61] at hg2
  have hp : (x-10)*(x-30)*(x-43)=0 := by simpa using hg2
  rcases mul_eq_zero.mp hp with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have hxx : x=10 := sub_eq_zero.mp h
      subst x
      left
      refine ⟨rfl,?_⟩
      unfold critical61G1 at hg1
      linear_combination hg1+41*h61
    · have hxx : x=30 := sub_eq_zero.mp h
      subst x
      right;left
      refine ⟨rfl,?_⟩
      unfold critical61G1 at hg1
      linear_combination hg1+388*h61
  · have hxx : x=43 := sub_eq_zero.mp h
    subst x
    right;right
    refine ⟨rfl,?_⟩
    unfold critical61G1 at hg1
    linear_combination hg1+804*h61

/-- Actual second partial derivatives of the smoothing polynomial. -/
def smoothingHxx (t x y : R) : R := 12*x^2-2*y+2*t*y^2
def smoothingHxy (t x y : R) : R := -2*x-2*y-1+4*t*x*y
def smoothingHyy (t x y : R) : R := 12*y^2-2*x+2*t*x^2

theorem actual_smoothing_hessian (t x y : R) :
    (Polynomial.derivative (smoothingDx (Polynomial.C t) Polynomial.X
      (Polynomial.C y) 1)).eval x=smoothingHxx t x y ∧
    (Polynomial.derivative (smoothingDy (Polynomial.C t) Polynomial.X
      (Polynomial.C y) 1)).eval x=smoothingHxy t x y ∧
    (Polynomial.derivative (smoothingDy (Polynomial.C t) (Polynomial.C x)
      Polynomial.X 1)).eval y=smoothingHyy t x y := by
  unfold smoothingDx smoothingDy nodeDx nodeDy smoothingHxx smoothingHxy smoothingHyy
  simp [Polynomial.derivative_mul,Polynomial.derivative_pow]
  constructor
  · ring
  constructor <;> ring

def smoothingHessianDet (t x y : R) : R :=
  smoothingHxx t x y*smoothingHyy t x y-smoothingHxy t x y^2

/-- Direct finite-field certificates, independent of a Gröbner program. -/
theorem critical61_points :
    (smoothing 7 10 10 1 : ZMod 61)=0 ∧
    (smoothingDx 7 10 10 1 : ZMod 61)=0 ∧
    (smoothingDy 7 10 10 1 : ZMod 61)=0 ∧
    (smoothing 7 30 43 1 : ZMod 61)=0 ∧
    (smoothingDx 7 30 43 1 : ZMod 61)=0 ∧
    (smoothingDy 7 30 43 1 : ZMod 61)=0 ∧
    (smoothing 7 43 30 1 : ZMod 61)=0 ∧
    (smoothingDx 7 43 30 1 : ZMod 61)=0 ∧
    (smoothingDy 7 43 30 1 : ZMod 61)=0 := by decide

theorem critical61_hessians :
    (smoothingHessianDet 7 10 10 : ZMod 61)=6 ∧
    (smoothingHessianDet 7 30 43 : ZMod 61)=16 ∧
    (smoothingHessianDet 7 43 30 : ZMod 61)=16 := by decide

theorem critical61_values :
    (((smoothing 7 10 10 1 : ℤ)/61:ℤ):ZMod 61)=38 ∧
    (((smoothing 7 30 43 1 : ℤ)/61:ℤ):ZMod 61)=21 ∧
    (((smoothing 7 43 30 1 : ℤ)/61:ℤ):ZMod 61)=21 := by decide

/-- Gradient equations at infinity force t²=4; this argument works over
any field where 2 is nonzero, rather than only the tested finite field. -/
theorem infinity_critical_parameter {K : Type*} [Field K] {t x y : K}
    (h2 : (2:K)≠0) (hnz : x≠0 ∨ y≠0)
    (hx : smoothingDx t x y 0=0) (hy : smoothingDy t x y 0=0) : t^2=4 := by
  have h4 : (4:K)≠0 := by convert mul_ne_zero h2 h2 using 1 <;> norm_num
  have hxn : x≠0 := by
    intro h
    rw [h] at hy
    have he : (4:K)*y^3=0 := by simpa [smoothingDy,nodeDy] using hy
    have hy0 : y=0 := pow_eq_zero ((mul_eq_zero.mp he).resolve_left h4)
    exact hnz.elim (fun hn => hn h) (fun hn => hn hy0)
  have hyn : y≠0 := by
    intro h
    rw [h] at hx
    have he : (4:K)*x^3=0 := by simpa [smoothingDx,nodeDx] using hx
    exact hxn (pow_eq_zero ((mul_eq_zero.mp he).resolve_left h4))
  have hex : 2*x^2+t*y^2=0 := by
    have he : (2*x)*(2*x^2+t*y^2)=0 := by
      unfold smoothingDx nodeDx at hx
      linear_combination hx
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero h2 hxn)
  have hey : 2*y^2+t*x^2=0 := by
    have he : (2*y)*(2*y^2+t*x^2)=0 := by
      unfold smoothingDy nodeDy at hy
      linear_combination hy
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero h2 hyn)
  have he : (t^2-4)*x^2=0 := by linear_combination t*hey-2*hex
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hxn))

theorem critical61_no_infinity {K : Type*} [Field K] [CharP K 61]
    (x y : K) (hnz : x≠0 ∨ y≠0) :
    ¬(smoothingDx 7 x y 0=0 ∧ smoothingDy 7 x y 0=0) := by
  rintro ⟨hx,hy⟩
  have h2 : (2:K)≠0 := by
    change ¬((2:ℕ):K)=0
    rw [CharP.cast_eq_zero_iff K 61 2]
    decide
  have he := infinity_critical_parameter (t:=(7:K)) (x:=x) (y:=y) h2 hnz hx hy
  have hn : (45:K)≠0 := by
    change ¬((45:ℕ):K)=0
    rw [CharP.cast_eq_zero_iff K 61 45]
    decide
  apply hn
  linear_combination he

def integralLiftRemainder1 (a b : R) : R := 290 * b + 1290 * b^2 + 2440 * b^3 + 3721 * b^4 + 290 * a + 2759 * a * b + 8479 * a * b^2 + 1290 * a^2 + 8479 * a^2 * b + 26047 * a^2 * b^2 + 2440 * a^3 + 3721 * a^4

theorem integral_lift_identity1 (a b : R) :
    smoothing 7 (10+61*a) (10+61*b) 1=61*(1441+61*integralLiftRemainder1 a b) := by
  unfold smoothing node integralLiftRemainder1
  ring

def integralLiftRemainder2 (a b : R) : R := 14038 * b + 17364 * b^2 + 10492 * b^3 + 3721 * b^4 + 14428 * a + 35973 * a * b + 25559 * a * b^2 + 18300 * a^2 + 36661 * a^2 * b + 26047 * a^2 * b^2 + 7320 * a^3 + 3721 * a^4

theorem integral_lift_identity2 (a b : R) :
    smoothing 7 (30+61*a) (43+61*b) 1=61*(258722+61*integralLiftRemainder2 a b) := by
  unfold smoothing node integralLiftRemainder2
  ring

def integralLiftRemainder3 (a b : R) : R := 14428 * b + 18300 * b^2 + 7320 * b^3 + 3721 * b^4 + 14038 * a + 35973 * a * b + 36661 * a * b^2 + 17364 * a^2 + 25559 * a^2 * b + 26047 * a^2 * b^2 + 10492 * a^3 + 3721 * a^4

theorem integral_lift_identity3 (a b : R) :
    smoothing 7 (43+61*a) (30+61*b) 1=61*(258722+61*integralLiftRemainder3 a b) := by
  unfold smoothing node integralLiftRemainder3
  ring

end ArithCoh.Parshin.IterationFourteen
