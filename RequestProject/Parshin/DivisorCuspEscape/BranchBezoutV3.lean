import Mathlib.FieldTheory.Separable
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.DivisorCuspEscape
variable {K : Type*} [Field K] [CharZero K]

namespace BranchBezoutV3

def derivativeBranch (q i y : K) : K := -(178/3)*q^2*i*y^3+(178/3)*q^2*i*y-(2131/6)*q*i*y^3+(2131/6)*q*i*y-(271/3)*i*y^3+(271/3)*i*y

def derivativeOther (q i y : K) : K := -178*q^2*i*y^2+(178/3)*q^2*i-(2131/2)*q*i*y^2+(2131/6)*q*i-271*i*y^2+(271/3)*i

def derivativeU (q i y : K) : K := (5599/5996544)*q^2*i*y+(9795/999424)*q*i*y+(12603/999424)*i*y

def derivativeV (q i y : K) : K := -(5599/17989632)*q^2*i*y^2+(5599/26984448)*q^2*i-(3265/999424)*q*i*y^2+(3265/1499136)*q*i-(4201/999424)*i*y^2+(4201/1499136)*i

theorem derivative_bezout (q i y : K) (hi : i^2 = -1) (hv : 1*q^3+8*q^2+10*q+12 = 0) :
    ((498311/40476672)*q^4*i^2+(32853589/161906688)*q^3*i^2+(2424899/2529792)*q^2*i^2+(1191329/999424)*q*i^2+(1138471/4497408)*i^2 : K) = 1 := by
  have hii : i^2+1=0 := by linear_combination hi
  linear_combination (-(498311/40476672)*q-(5635879/53968896) : K)*hv + ((498311/40476672)*q^4+(32853589/161906688)*q^3+(2424899/2529792)*q^2+(1191329/999424)*q+(1138471/4497408) : K)*hii

def derivativeBranchPolynomial (q i : K) : Polynomial K := Polynomial.C (0 : K)*Polynomial.X^0 + Polynomial.C ((178/3)*q^2*i+(2131/6)*q*i+(271/3)*i : K)*Polynomial.X^1 + Polynomial.C (0 : K)*Polynomial.X^2 + Polynomial.C (-(178/3)*q^2*i-(2131/6)*q*i-(271/3)*i : K)*Polynomial.X^3

def derivativeOtherPolynomial (q i : K) : Polynomial K := Polynomial.C ((178/3)*q^2*i+(2131/6)*q*i+(271/3)*i : K)*Polynomial.X^0 + Polynomial.C (0 : K)*Polynomial.X^1 + Polynomial.C (-178*q^2*i-(2131/2)*q*i-271*i : K)*Polynomial.X^2

def derivativeUPolynomial (q i : K) : Polynomial K := Polynomial.C (0 : K)*Polynomial.X^0 + Polynomial.C ((5599/5996544)*q^2*i+(9795/999424)*q*i+(12603/999424)*i : K)*Polynomial.X^1

def derivativeVPolynomial (q i : K) : Polynomial K := Polynomial.C ((5599/26984448)*q^2*i+(3265/1499136)*q*i+(4201/1499136)*i : K)*Polynomial.X^0 + Polynomial.C (0 : K)*Polynomial.X^1 + Polynomial.C (-(5599/17989632)*q^2*i-(3265/999424)*q*i-(4201/999424)*i : K)*Polynomial.X^2

theorem derivative_polynomial_bezout (q i : K) (hi : i^2 = -1) (hv : 1*q^3+8*q^2+10*q+12=0) :
    derivativeUPolynomial q i*derivativeBranchPolynomial q i+
      derivativeVPolynomial q i*derivativeOtherPolynomial q i=1 := by
  apply Polynomial.funext
  intro y
  have hh := derivative_bezout q i y hi hv
  simp [derivativeBranchPolynomial,derivativeOtherPolynomial,derivativeUPolynomial,derivativeVPolynomial]
  linear_combination hh

theorem derivative_coprime (q i : K) (hi : i^2 = -1) (hv : 1*q^3+8*q^2+10*q+12=0) :
    IsCoprime (derivativeBranchPolynomial q i) (derivativeOtherPolynomial q i) :=
  ⟨derivativeUPolynomial q i,derivativeVPolynomial q i,derivative_polynomial_bezout q i hi hv⟩

theorem actual_derivative (q i : K) :
    (derivativeBranchPolynomial q i).derivative=derivativeOtherPolynomial q i := by
  apply Polynomial.funext
  intro y
  simp [derivativeBranchPolynomial,derivativeOtherPolynomial,Polynomial.derivative_pow]
  ring

theorem branch_separable (q i : K) (hi : i^2 = -1) (hv : 1*q^3+8*q^2+10*q+12=0) :
    (derivativeBranchPolynomial q i).Separable := by
  rw [Polynomial.separable_def,actual_derivative]
  exact derivative_coprime q i hi hv

theorem derivative_no_common_root (q i y : K) (hi : i^2 = -1) (hv : 1*q^3+8*q^2+10*q+12=0)
    (hf : derivativeBranch q i y=0) (hg : derivativeOther q i y=0) : False := by
  have hh := derivative_bezout q i y hi hv
  have hz : derivativeBranch q i y*derivativeU q i y+derivativeOther q i y*derivativeV q i y=0 := by rw [hf,hg]; ring
  unfold derivativeBranch derivativeOther derivativeU derivativeV at hz
  have hc : (1:K)=0 := by linear_combination hz-hh
  exact one_ne_zero hc

def projectionBranch (q i y : K) : K := -(178/3)*q^2*i*y^3+(178/3)*q^2*i*y-(2131/6)*q*i*y^3+(2131/6)*q*i*y-(271/3)*i*y^3+(271/3)*i*y

def projectionOther (q i y : K) : K := -(7/3)*q^2*i*y-(5/9)*q^2-(22/3)*q*i*y-(52/9)*q-8*y^2-(20/9)

def projectionU (q i y : K) : K := (431024599/279774756864)*q^2*i*y+(172466455/104915533824)*q^2+(528525659/46629126144)*q*i*y+(517391057/52457766912)*q+(22184507/5181014016)*i*y+(52432979/17485922304)

def projectionV (q i y : K) : K := (181/3888)*q^2*i*y-(8347/165888)*q^2*y^2+(43/2048)*q^2+(581/1944)*q*i*y-(35629/82944)*q*y^2+(157/1024)*q-(8/81)*i*y-(18919/27648)*y^2+(165/1024)

theorem projection_bezout (q i y : K) (hi : i^2 = -1) (hv : 1*q^3+8*q^2+10*q+12 = 0) :
    (-(38361189311/419662135296)*q^4*i^2*y^4-(7224538177/419662135296)*q^4*i^2*y^2+(3127137601/157373300736)*q^4*i*y^3+(3569502911/157373300736)*q^4*i*y+(41735/1492992)*q^4*y^2-(215/18432)*q^4-(2047444228093/1678648541184)*q^3*i^2*y^4+(303745177597/1678648541184)*q^3*i^2*y^2+(42435726017/209831067648)*q^3*i*y^3+(46648931647/209831067648)*q^3*i*y+(395167/746496)*q^3*y^2-(1903/9216)*q^3-(115903427675/26228883456)*q^2*i^2*y^4+(64462074971/26228883456)*q^2*i^2*y^2+(1786435951/3278610432)*q^2*i*y^3+(1815425681/3278610432)*q^2*i*y+(8347/20736)*q^2*y^4+(2094575/746496)*q^2*y^2-(9419/9216)*q^2-(711937566931/279774756864)*q*i^2*y^4+(914572781779/279774756864)*q*i^2*y^2+(211245176519/314746601472)*q*i*y^3+(214281578809/314746601472)*q*i*y+(35629/10368)*q*y^4+(85885/23328)*q*y^2-(1465/1152)*q-(6012001397/15543042048)*i^2*y^4+(6012001397/15543042048)*i^2*y^2+(27238774819/52457766912)*i*y^3+(25722701789/52457766912)*i*y+(18919/3456)*y^4+(14405/62208)*y^2-(275/768) : K) = 1 := by
  have hii : i^2+1=0 := by linear_combination hi
  linear_combination ((3127137601/157373300736)*q*i*y^3+(3569502911/157373300736)*q*i*y+(38361189311/419662135296)*q*y^4+(18955745857/419662135296)*q*y^2-(215/18432)*q+(27238774819/629493202944)*i*y^3+(25722701789/629493202944)*i*y+(91098463349/186516504576)*y^4-(804275239/62172168192)*y^2-(1043/9216) : K)*hv + (-(38361189311/419662135296)*q^4*y^4-(7224538177/419662135296)*q^4*y^2-(2047444228093/1678648541184)*q^3*y^4+(303745177597/1678648541184)*q^3*y^2-(115903427675/26228883456)*q^2*y^4+(64462074971/26228883456)*q^2*y^2-(711937566931/279774756864)*q*y^4+(914572781779/279774756864)*q*y^2-(6012001397/15543042048)*y^4+(6012001397/15543042048)*y^2 : K)*hii

def projectionBranchPolynomial (q i : K) : Polynomial K := Polynomial.C (0 : K)*Polynomial.X^0 + Polynomial.C ((178/3)*q^2*i+(2131/6)*q*i+(271/3)*i : K)*Polynomial.X^1 + Polynomial.C (0 : K)*Polynomial.X^2 + Polynomial.C (-(178/3)*q^2*i-(2131/6)*q*i-(271/3)*i : K)*Polynomial.X^3

def projectionOtherPolynomial (q i : K) : Polynomial K := Polynomial.C (-(5/9)*q^2-(52/9)*q-(20/9) : K)*Polynomial.X^0 + Polynomial.C (-(7/3)*q^2*i-(22/3)*q*i : K)*Polynomial.X^1 + Polynomial.C (-8 : K)*Polynomial.X^2

def projectionUPolynomial (q i : K) : Polynomial K := Polynomial.C ((172466455/104915533824)*q^2+(517391057/52457766912)*q+(52432979/17485922304) : K)*Polynomial.X^0 + Polynomial.C ((431024599/279774756864)*q^2*i+(528525659/46629126144)*q*i+(22184507/5181014016)*i : K)*Polynomial.X^1

def projectionVPolynomial (q i : K) : Polynomial K := Polynomial.C ((43/2048)*q^2+(157/1024)*q+(165/1024) : K)*Polynomial.X^0 + Polynomial.C ((181/3888)*q^2*i+(581/1944)*q*i-(8/81)*i : K)*Polynomial.X^1 + Polynomial.C (-(8347/165888)*q^2-(35629/82944)*q-(18919/27648) : K)*Polynomial.X^2

theorem projection_polynomial_bezout (q i : K) (hi : i^2 = -1) (hv : 1*q^3+8*q^2+10*q+12=0) :
    projectionUPolynomial q i*projectionBranchPolynomial q i+
      projectionVPolynomial q i*projectionOtherPolynomial q i=1 := by
  apply Polynomial.funext
  intro y
  have hh := projection_bezout q i y hi hv
  simp [projectionBranchPolynomial,projectionOtherPolynomial,projectionUPolynomial,projectionVPolynomial]
  linear_combination hh

theorem projection_coprime (q i : K) (hi : i^2 = -1) (hv : 1*q^3+8*q^2+10*q+12=0) :
    IsCoprime (projectionBranchPolynomial q i) (projectionOtherPolynomial q i) :=
  ⟨projectionUPolynomial q i,projectionVPolynomial q i,projection_polynomial_bezout q i hi hv⟩

theorem projection_no_common_root (q i y : K) (hi : i^2 = -1) (hv : 1*q^3+8*q^2+10*q+12=0)
    (hf : projectionBranch q i y=0) (hg : projectionOther q i y=0) : False := by
  have hh := projection_bezout q i y hi hv
  have hz : projectionBranch q i y*projectionU q i y+projectionOther q i y*projectionV q i y=0 := by rw [hf,hg]; ring
  unfold projectionBranch projectionOther projectionU projectionV at hz
  have hc : (1:K)=0 := by linear_combination hz-hh
  exact one_ne_zero hc

end BranchBezoutV3
end ArithCoh.Parshin.DivisorCuspEscape
