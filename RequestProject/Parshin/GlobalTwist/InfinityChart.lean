import Mathlib.Tactic
set_option autoImplicit false
namespace ArithCoh.Parshin.GlobalTwist
variable {R : Type*} [CommRing R]
def binary (x z : R) := (x^2+2*z^2)*(x^2-8*x*z-2*z^2)

theorem infinity_chart {K : Type*} [Field K] (b xi x y z : K) (hb : b ≠ 0) :
    b^2*((x*z-(1/b-xi)*y^2)^2-(1/b)^2*binary x z)=
    (b*x*z-(1-xi*b)*y^2)^2-binary x z := by
  field_simp
  <;> ring

theorem infinity_special_fibre (xi x y z : R) :
    ((0:R)*x*z-(1-xi*0)*y^2)^2-binary x z=y^4-binary x z := by ring

theorem cusp_factor (a xi : R) :
    432*a^4-1-(a-xi)*432*(a^3+xi*a^2+xi^2*a+xi^3)=432*xi^4-1 := by ring

theorem chosen_cusp_factor (a xi : R) (hxi : 432*xi^4=1) :
    432*a^4-1=(a-xi)*432*(a^3+xi*a^2+xi^2*a+xi^3) := by
  linear_combination cusp_factor a xi + hxi

theorem cofactor_at_cusp (xi : R) :
    432*(xi^3+xi*xi^2+xi^2*xi+xi^3)=1728*xi^3 := by ring

theorem cusp_nonzero [Nontrivial R] (xi : R) (hxi : 432*xi^4=1) : xi ≠ 0 := by
  intro h
  simp [h] at hxi

theorem cofactor_nonzero {K : Type*} [Field K] (xi : K)
    (hxi : 432*xi^4=1) (h1728 : (1728:K) ≠ 0) :
    432*(xi^3+xi*xi^2+xi^2*xi+xi^3) ≠ 0 := by
  rw [cofactor_at_cusp]
  exact mul_ne_zero h1728 (pow_ne_zero 3 (cusp_nonzero xi hxi))

theorem explicit_cusp_field {K : Type*} [Field K] [CharZero K]
    (r : K) (h : r^4=3) : 432*(r/6)^4=1 := by
  calc
    432*(r/6)^4 = r^4/3 := by ring
    _ = 1 := by rw [h]; norm_num

def f (x : R) := x^4-8*x^3-16*x-4
def fp (x : R) := 4*x^3-24*x^2-16

theorem bezout (x : R) :
    (-8*x^2+52*x-20)*f x+(2*x^3-17*x^2+7*x-22)*fp x=432 := by
  unfold f fp
  ring

theorem infinity_affine_partials {K : Type*} [Field K] (x y : K)
    (h4 : (4:K) ≠ 0) (h432 : (432:K) ≠ 0) (h : y^4=f x) :
    4*y^3 ≠ 0 ∨ fp x ≠ 0 := by
  by_cases hy : y=0
  · right
    have hf : f x=0 := by rw [← h,hy]; simp
    intro hd
    have hb := bezout x
    rw [hf,hd] at hb
    exact h432 (by simpa using hb.symm)
  · left
    exact mul_ne_zero h4 (pow_ne_zero 3 hy)

theorem infinity_at_infinity {K : Type*} [Field K] (x y : K)
    (hx : x ≠ 0) (h4 : (4:K) ≠ 0) (h : y^4=x^4) : 4*y^3 ≠ 0 := by
  have hy : y ≠ 0 := by
    intro hy
    have hn := pow_ne_zero 4 hx
    apply hn
    rw [← h,hy]
    simp
  exact mul_ne_zero h4 (pow_ne_zero 3 hy)
end ArithCoh.Parshin.GlobalTwist
#print axioms ArithCoh.Parshin.GlobalTwist.infinity_chart
#print axioms ArithCoh.Parshin.GlobalTwist.infinity_special_fibre
#print axioms ArithCoh.Parshin.GlobalTwist.cusp_factor
#print axioms ArithCoh.Parshin.GlobalTwist.chosen_cusp_factor
#print axioms ArithCoh.Parshin.GlobalTwist.cofactor_at_cusp
#print axioms ArithCoh.Parshin.GlobalTwist.cusp_nonzero
#print axioms ArithCoh.Parshin.GlobalTwist.cofactor_nonzero
#print axioms ArithCoh.Parshin.GlobalTwist.explicit_cusp_field
#print axioms ArithCoh.Parshin.GlobalTwist.bezout
#print axioms ArithCoh.Parshin.GlobalTwist.infinity_affine_partials
#print axioms ArithCoh.Parshin.GlobalTwist.infinity_at_infinity
