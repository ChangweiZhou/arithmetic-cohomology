import Mathlib.Tactic

/-! Exact identities for the source family; no stable-scheme assertions. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.ThicknessFamily
variable {K : Type*} [Field K] [CharZero K]
def affine (t x y : K) : K := t*(x^4+1)+x^2-2*x*y^2+(1+t)*y^4
def dx (t x y : K) : K := 2*x*(2*t*x^2+1)-2*y^2
def dy (t x y : K) : K := 4*y*((1+t)*y^2-x)

theorem weighted_elimination (s w x y z : K)
    (hQ : x*z-y^2=s*w) (hW : w^2=-(x^4+y^4+z^4)) :
    (x*z-y^2)^2+s^2*(x^4+y^4+z^4)=0 := by
  rw [hQ, mul_pow, hW]
  ring

theorem conic_branch (u v : K) :
    (u^2)^4+(u*v)^4+(v^2)^4=u^8+u^4*v^4+v^8 := by ring

/-- The branch octic and its formal derivative have no common root. -/
theorem octic_no_common_root (u : K) (h : u^8+u^4+1=0) :
    8*u^7+4*u^3 ≠ 0 := by
  intro hd
  have hu : u ≠ 0 := by intro hz; simp [hz] at h
  have he : 2*u^4+1=0 := by
    have hf : 4*u^3*(2*u^4+1)=0 := by linear_combination hd
    exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hu))
  have bad : (3:K)=0 := by linear_combination 4*h - (2*u^4+1)*he
  norm_num at bad

theorem y_zero_parameter (t x : K) (ht : t ≠ 0) (h : affine t x 0=0)
    (hx : dx t x 0=0) : (2*t-1)*(2*t+1)=0 := by
  norm_num [affine, dx] at h hx
  by_cases hz : x=0
  · subst x; simp at h; exact (ht h).elim
  · have he : 2*t*x^2+1=0 :=
      hx.resolve_left hz
    linear_combination (4*t)*h - (2*t*x^2+1)*he

theorem two_conic_factorization (alpha x y z : K) (ha : alpha^2 = -3) :
    2*((x*z-y^2)^2-(3/2:K)*(x^4+y^4+z^4)) =
    -(y^2+2*x*z+alpha*(x^2-z^2))*(y^2+2*x*z-alpha*(x^2-z^2)) := by
  linear_combination -(x^2-z^2)^2*ha

theorem specialization_offset (a : K) (ha : a+1 ≠ 0) :
    a/(a+1)+(1/2:K)=(3*a+1)/(2*(a+1)) := by field_simp; ring
end ArithCoh.Parshin.ThicknessFamily
