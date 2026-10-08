import RequestProject.Parshin.MovingQuartic.QuarticOverlap
import RequestProject.Parshin.K4Pencil.Congruence
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwelve
open Polynomial
variable {R : Type*} [CommRing R]

def F (s x y : R) : R :=
  (s-1)*y^4-y^3-2*s*x*y^2-(x^3+2*x+3)*y-(x^2+1)^2
def Fx (s x y : R) : R := -2*s*y^2-(3*x^2+2)*y-4*x*(x^2+1)
def Fy (s x y : R) : R := 4*(s-1)*y^3-3*y^2-4*s*x*y-(x^3+2*x+3)
def Fxx (x y : R) : R := -6*x*y-12*x^2-4
def Fxy (s x y : R) : R := -4*s*y-3*x^2-2
def Fyy (s x y : R) : R := 12*(s-1)*y^2-6*y-4*s*x
def Hessian (s x y : R) : R := Fxx x y*Fyy s x y-(Fxy s x y)^2

def xSlice (s y : R) : Polynomial R :=
  C ((s-1)*y^4-y^3-3*y-1)-C (2*s*y^2+2*y)*X-2*X^2-C y*X^3-X^4
def ySlice (s x : R) : Polynomial R :=
  C (s-1)*X^4-X^3-C (2*s*x)*X^2-C (x^3+2*x+3)*X-C ((x^2+1)^2)

theorem actual_slices (s x y : R) : (xSlice s y).eval x=F s x y ∧
    (ySlice s x).eval y=F s x y := by
  constructor <;> simp [xSlice,ySlice,F] <;> ring

theorem actual_derivatives (s x y : R) :
    (xSlice s y).derivative.eval x=Fx s x y ∧
    (ySlice s x).derivative.eval y=Fy s x y := by
  constructor <;> simp [xSlice,ySlice,Fx,Fy,derivative_mul,derivative_pow] <;> ring

theorem actual_second_derivatives (s x y : R) :
    (xSlice s y).derivative.derivative.eval x=Fxx x y ∧
    (ySlice s x).derivative.derivative.eval y=Fyy s x y := by
  constructor <;> simp [xSlice,ySlice,Fxx,Fyy,derivative_mul,derivative_pow] <;> ring

theorem prior_equation (k x y : R) :
    (ArithCoh.Parshin.MovingQuartic.quartic k 2).eval₂ (evalRingHom y) x=F (k^2) x y := by
  rw [ArithCoh.Parshin.MovingQuartic.quartic_eval]
  unfold F
  ring

/-- Exact critical-point data at the dyadic lift, for every parameter. -/
theorem dyadic_lift (s : R) :
    F s (-1) 0= -4 ∧ Fx s (-1) 0=8 ∧ Fy s (-1) 0=0 ∧
    Hessian s (-1) 0= -64*s-25 := by
  norm_num [F,Fx,Fy,Hessian,Fxx,Fxy,Fyy]
  ring

/-- Uniform congruence certificates; no Hensel lift or thickness theorem
is asserted simply from these equalities. -/
theorem five_lift (m : ℤ) :
    F ((5*m)^2) 17 20-25=125*(29280*m^2-2809) ∧
    Fx ((5*m)^2) 17 20=25*(-800*m^2-1484) ∧
    Fy ((5*m)^2) 17 20=25*(30640*m^2-1526) := by
  unfold F Fx Fy
  constructor
  · ring
  · constructor <;> ring

theorem five_uniform_congruences (m : ℤ) :
    (125:ℤ)∣F ((5*m)^2) 17 20-25 ∧
    (25:ℤ)∣Fx ((5*m)^2) 17 20 ∧ (25:ℤ)∣Fy ((5*m)^2) 17 20 := by
  obtain ⟨hf,hx,hy⟩ := five_lift m
  exact ⟨⟨_,hf⟩,⟨_,hx⟩,⟨_,hy⟩⟩

def taylorTail (s x y h u v : R) : R :=
  u^2*(-3*x*y-6*x^2-2)+u*v*Fxy s x y+v^2*(6*(s-1)*y^2-3*y-2*s*x)+
  h*(u^3*(-4*x-y)-3*x*u^2*v-2*s*u*v^2+v^3*(4*(s-1)*y-1))+
  h^2*(-u^4-u^3*v+(s-1)*v^4)

/-- Exact bivariate Taylor identity on the actual family, over any ring. -/
theorem taylor_identity (s x y h u v : R) :
    F s (x+h*u) (y+h*v)-F s x y-h*u*Fx s x y-h*v*Fy s x y=
      h^2*taylorTail s x y h u v := by
  unfold F Fx Fy taylorTail Fxy
  ring

/-- The value remains 25 modulo 125 throughout the full critical-lift
congruence class, for all three integral variables. -/
theorem five_critical_class_congruence (m u v : ℤ) :
    (125:ℤ)∣F ((5*m)^2) (17+25*u) (20+25*v)-25 := by
  obtain ⟨hf,hx,hy⟩ := five_lift m
  have ht := taylor_identity ((5*m)^2) (17:ℤ) 20 25 u v
  refine ⟨29280*m^2-2809+5*u*(-800*m^2-1484)+
    5*v*(30640*m^2-1526)+5*taylorTail ((5*m)^2) 17 20 25 u v, ?_⟩
  linear_combination ht+hf+25*u*hx+25*v*hy

theorem five_critical_class_order (m u v : ℤ) :
    F ((5*m)^2) (17+25*u) (20+25*v)≠0 ∧
    padicValInt 5 (F ((5*m)^2) (17+25*u) (20+25*v))=2 := by
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hc : padicValInt 5 (25:ℤ)=2 := by
    change padicValNat 5 (5^2)=2
    exact padicValNat.prime_pow 2
  have hh := ArithCoh.Parshin.K4Pencil.valuation_stable (p:=5) (c:=25)
    (v:=F ((5*m)^2) (17+25*u) (20+25*v)) (by norm_num)
    (by simpa [hc] using five_critical_class_congruence m u v)
  simpa [hc] using hh

theorem dyadic_critical_class_congruence (s u v : ℤ) :
    (8:ℤ)∣F s (-1+4*u) (4*v)-(-4) := by
  obtain ⟨hf,hx,hy,_⟩ := dyadic_lift s
  have ht := taylor_identity s (-1:ℤ) 0 4 u v
  simp only [zero_add] at ht
  refine ⟨4*u+2*taylorTail s (-1) 0 4 u v, ?_⟩
  linear_combination ht+hf+4*u*hx+4*v*hy

theorem dyadic_critical_class_order (s u v : ℤ) :
    F s (-1+4*u) (4*v)≠0 ∧
    padicValInt 2 (F s (-1+4*u) (4*v))=2 := by
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hc : padicValInt 2 (-4:ℤ)=2 := by
    change padicValNat 2 (2^2)=2
    exact padicValNat.prime_pow 2
  have hh := ArithCoh.Parshin.K4Pencil.valuation_stable (p:=2) (c:= -4)
    (v:=F s (-1+4*u) (4*v)) (by norm_num)
    (by simpa [hc] using dyadic_critical_class_congruence s u v)
  simpa [hc] using hh

theorem dyadic_hessian_unit (s : ℤ) : ¬(2:ℤ)∣Hessian s (-1) 0 := by
  have hd : (2:ℤ)∣Hessian s (-1) 0+1 := by
    refine ⟨-32*s-12,?_⟩
    rw [(dyadic_lift s).2.2.2]
    ring
  intro h
  have := dvd_sub hd h
  norm_num at this

theorem five_hessian_unit (m : ℤ) : ¬(5:ℤ)∣Hessian ((5*m)^2) 17 20 := by
  have hd : (5:ℤ)∣Hessian ((5*m)^2) 17 20+1 := by
    refine ⟨-800000*m^4-131109120*m^2+5272776,?_⟩
    unfold Hessian Fxx Fxy Fyy
    ring
  intro h
  have := dvd_sub hd h
  norm_num at this

end ArithCoh.Parshin.IterationTwelve
