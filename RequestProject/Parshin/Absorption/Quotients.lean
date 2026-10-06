module
public import RequestProject.Parshin.Tangential
set_option autoImplicit false
set_option maxHeartbeats 8000000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Absorption
variable {R : Type*} [CommRing R]
def L (s a : R) := 1-(a+2)*s^2
def Rfactor (s a : R) := 1-(a-2)*s^2
def M (s a : R) := -1-(6-a)*s^2
def ciani (s a x y z : R) := L s a*(x^4+y^4)+z^4+2*M s a*x^2*y^2-2*x^2*z^2+2*y^2*z^2
def q1 (s a y z : R) := 16*Rfactor s a*y^4+16*y^2*z^2+(a+2)*z^4
def q2 (s a x z : R) := 16*Rfactor s a*x^4-16*x^2*z^2+(a+2)*z^4

theorem ciani_actual (s a x y z : R) :
    Tangential.sliceF s a (x+y) z (x-y) = ciani s a x y z := by
  simp only [Tangential.sliceF,Tangential.sliceH,ciani,L,M]; ring

theorem sign_actions (s a x y z : R) : ciani s a (-x) y z = ciani s a x y z ∧
    ciani s a x (-y) z = ciani s a x y z ∧ ciani s a x y (-z) = ciani s a x y z := by
  unfold ciani; constructor; ring; constructor <;> ring

theorem quotient_square_x (s a x y z : R) :
    (L s a*x^2+M s a*y^2-z^2)^2-L s a*ciani s a x y z = s^2*q1 s a y z := by
  simp only [L,M,ciani,q1,Rfactor]; ring

theorem quotient_square_y (s a x y z : R) :
    (L s a*y^2+M s a*x^2+z^2)^2-L s a*ciani s a x y z = s^2*q2 s a x z := by
  simp only [L,M,ciani,q2,Rfactor]; ring

theorem quotient_original_Y (s a x z w : R) :
    (x*z-(x*z-s*w))^2-s^2*Tangential.sliceH a x z = s^2*(w^2-Tangential.sliceH a x z) := by ring

theorem quotient_twist {K : Type*} [CommRing K] (s a x z i : K) (hi : i^2 = -1) :
    q2 s a x (i*z) = q1 s a x z := by
  have h4 : i^4 = 1 := by
    calc i^4 = (i^2)^2 := by ring
         _ = 1 := by rw [hi]; ring
  unfold q1 q2
  simp only [mul_pow,hi,h4]; ring

theorem branch_factor (s a : R) :
    16^2-4*(16*Rfactor s a)*(a+2) = -64*(a-2)*L s a := by unfold Rfactor L; ring

theorem quartic_invariants (A B C : R) :
    4*(B^2+12*A*C)^3-(72*A*B*C-2*B^3)^2 = 432*A*C*(B^2-4*A*C)^2 := by ring

theorem cubic_invariants (A B C : R) :
    16*((-2*B)^2-3*(B^2-4*A*C)) = 16*(B^2+12*A*C) ∧
    16*(B^2-4*A*C)^2*((-2*B)^2-4*(B^2-4*A*C)) = 256*A*C*(B^2-4*A*C)^2 := by
  constructor <;> ring

def quarticJ {K : Type*} [Field K] (A B C : K) := 16*(B^2+12*A*C)^3/(A*C*(B^2-4*A*C)^2)
def j0 {K : Type*} [Field K] (a : K) := 16*(a^2+12)^3/(a^2-4)^2
def j1 {K : Type*} [Field K] (s a : K) :=
  64*(10+3*a-3*(a^2-4)*s^2)^3/((a+2)*(a-2)^2*Rfactor s a*(L s a)^2)

theorem first_j {K : Type*} [Field K] (a : K) : quarticJ 1 a 1 = j0 a := by simp [quarticJ,j0]

theorem other_j {K : Type*} [Field K] [CharZero K] {s a : K}
    (hA : a+2 ≠ 0) (hB : a-2 ≠ 0) (hL : L s a ≠ 0) (hR : Rfactor s a ≠ 0) :
    quarticJ (16*Rfactor s a) 16 (a+2) = j1 s a ∧
    quarticJ (16*Rfactor s a) (-16) (a+2) = j1 s a := by
  have hb := branch_factor s a
  have hn : (16:K)^2+12*(16*Rfactor s a)*(a+2) = 64*(10+3*a-3*(a^2-4)*s^2) := by
    unfold Rfactor; ring
  have hpos : quarticJ (16*Rfactor s a) 16 (a+2) = j1 s a := by
    unfold quarticJ j1
    rw [hb,hn]
    field_simp
    <;> ring
  refine ⟨hpos,?_⟩
  simpa only [quarticJ,neg_sq] using hpos

theorem central_j : j0 (0:ℚ) = 1728 ∧ j1 (0:ℚ) 0 = 8000 := by norm_num [j0,j1,L,Rfactor]

/-- Exact birational-coordinate identities, before quotient/Jacobian realization. -/
theorem quartic_to_cubic {K : Type*} [Field K] (A B rho w t : K) (ht : t ≠ 0) :
    t^2*((2*rho*(w+rho)/t^2)^2-4*A*rho^2)-4*rho^2*(2*rho*(w+rho)/t^2+B) =
      4*rho^2/t^2*(w^2-A*t^4-B*t^2-rho^2) := by field_simp <;> ring

theorem cubic_coordinate (A B C xi : R) :
    (xi+B)*((xi+B)^2-2*B*(xi+B)+B^2-4*A*C) = (xi+B)*(xi^2-4*A*C) := by ring

/-- Four distinct branch points are reduced to the explicit even-quartic
nonvanishing factors. This is algebraic separability, before the genus-one
quotient interpretation. -/
theorem even_quartic_simple_root {K : Type*} [Field K] {A B C t : K}
    (h2 : (2:K) ≠ 0) (hC : C ≠ 0) (hdisc : B^2-4*A*C ≠ 0)
    (hroot : A*t^4+B*t^2+C = 0) : 4*A*t^3+2*B*t ≠ 0 := by
  intro hderiv
  have ht : t ≠ 0 := by intro h; rw [h] at hroot; simp at hroot; exact hC hroot
  have hfact : 2*t*(2*A*t^2+B) = 0 := by linear_combination hderiv
  have hq : 2*A*t^2+B = 0 := (mul_eq_zero.mp hfact).resolve_left (mul_ne_zero h2 ht)
  apply hdisc
  linear_combination (2*A*t^2+B)*hq-4*A*hroot

end ArithCoh.Parshin.Absorption
