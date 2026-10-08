import RequestProject.Parshin.IterationTwelve.Local

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwelve
variable {R : Type*} [CommRing R]

/-- The actual y-polynomial for the x partial derivative. -/
def fxYSlice (s x : R) : Polynomial R :=
  -Polynomial.C (2*s)*Polynomial.X^2-
  Polynomial.C (3*x^2+2)*Polynomial.X-Polynomial.C (4*x*(x^2+1))

theorem actual_mixed_derivative (s x y : R) :
    (fxYSlice s x).eval y=Fx s x y ∧
    (fxYSlice s x).derivative.eval y=Fxy s x y := by
  constructor <;> simp [fxYSlice,Fx,Fxy,Polynomial.derivative_mul,
    Polynomial.derivative_pow] <;> ring

def eliminationA (x y : R) : R :=
  -2*y^4-(3*x^2+4)*y^3-4*x*(x^2+1)*y^2+(4*x^3-6)*y+
    2*(x^2+1)*(3*x^2-1)
def eliminationB (x y : R) : R :=
  -4*y^4-(6*x^2+7)*y^3-8*x*(x^2+1)*y^2+(5*x^3+2*x-3)*y+
    8*x^2*(x^2+1)

/-- Elimination is an exact combination of the actual equation and its
partials. These equalities hold in every commutative ring. -/
theorem elimination_identities (s x y : R) :
    eliminationA x y=2*F s x y+(y^2-2*x)*Fx s x y ∧
    eliminationB x y=y*Fy s x y+(2*y^2-2*x)*Fx s x y := by
  unfold eliminationA eliminationB F Fx Fy
  constructor <;> ring

theorem critical_elimination {s x y : R}
    (hf : F s x y=0) (hx : Fx s x y=0) (hy : Fy s x y=0) :
    eliminationA x y=0 ∧ eliminationB x y=0 := by
  obtain ⟨ha,hb⟩ := elimination_identities s x y
  simp only [hf,hx,hy,mul_zero,add_zero] at ha hb
  exact ⟨ha,hb⟩

variable {K : Type*} [Field K] [CharZero K]

/-- Characteristic-zero exclusion of y=0 uses the actual equation, not an
assumed property of a resultant. It works over every characteristic-zero
field, including algebraic extensions. -/
theorem critical_y_ne_zero {s x y : K}
    (hf : F s x y=0) (hy : Fy s x y=0) : y≠0 := by
  intro hzero
  subst y
  have hs : (x^2+1)^2=0 := by simpa [F] using hf
  have hx : x^2+1=0 := (sq_eq_zero_iff).mp hs
  have hcy : x^3+2*x+3=0 := by
    unfold Fy at hy
    norm_num at hy
    linear_combination -hy
  have hlin : x+3=0 := by linear_combination hcy-x*hx
  have hten : (10:K)=0 := by linear_combination hx-(x-3)*hlin
  norm_num at hten

theorem critical_parameter {s x y : K} (hy : y≠0) (hx : Fx s x y=0) :
    s= -((3*x^2+2)*y+4*x*(x^2+1))/(2*y^2) := by
  unfold Fx at hx
  field_simp
  linear_combination -hx

end ArithCoh.Parshin.IterationTwelve
