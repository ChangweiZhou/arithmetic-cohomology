import Mathlib.Tactic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace ArithCoh.Parshin.IterationEighteen
variable {R : Type*} [CommRing R]

def fourLines (x y z : R) : R := x*y*z*(x+y+z)
def k4Quartic (x y z : R) : R := fourLines x y z+7*(x^4+y^4+z^4)
def k4Dx (x y z : R) : R := y*z*(2*x+y+z)+28*x^3
def k4Dy (x y z : R) : R := x*z*(x+2*y+z)+28*y^3
def k4Dz (x y z : R) : R := x*y*(x+y+2*z)+28*z^3

theorem k4_euler (x y z : R) :
    x*k4Dx x y z+y*k4Dy x y z+z*k4Dz x y z=4*k4Quartic x y z := by
  unfold k4Dx k4Dy k4Dz k4Quartic fourLines
  ring

theorem k4_swap_xy (x y z : R) :
    k4Quartic y x z=k4Quartic x y z ∧
    k4Dx y x z=k4Dy x y z ∧ k4Dy y x z=k4Dx x y z := by
  unfold k4Quartic fourLines k4Dx k4Dy
  constructor
  · ring
  constructor <;> ring

theorem k4_swap_xz (x y z : R) :
    k4Quartic z y x=k4Quartic x y z ∧
    k4Dx z y x=k4Dz x y z ∧ k4Dy z y x=k4Dy x y z := by
  unfold k4Quartic fourLines k4Dx k4Dy k4Dz
  constructor
  · ring
  constructor <;> ring

theorem k4_scale (a x y z : R) :
    k4Quartic (a*x) (a*y) (a*z)=a^4*k4Quartic x y z ∧
    k4Dx (a*x) (a*y) (a*z)=a^3*k4Dx x y z ∧
    k4Dy (a*x) (a*y) (a*z)=a^3*k4Dy x y z := by
  unfold k4Quartic fourLines k4Dx k4Dy
  constructor
  · ring
  constructor <;> ring

/-- Complete special-fibre critical support over every extension field of F7.
The six alternatives are the six pairwise intersections of the four lines. -/
theorem k4_special_support {K : Type*} [Field K] [CharP K 7] {x y z : K}
    (hf : k4Quartic x y z=0) (hx : k4Dx x y z=0)
    (hy : k4Dy x y z=0) (hz : k4Dz x y z=0) :
    (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0) ∨
    (x=0 ∧ y+z=0) ∨ (y=0 ∧ x+z=0) ∨ (z=0 ∧ x+y=0) := by
  have h7 : (7:K)=0 := CharP.cast_eq_zero K 7
  have h28 : (28:K)=0 := by linear_combination 4*h7
  simp only [k4Quartic,k4Dx,k4Dy,k4Dz,h7,h28,zero_mul,add_zero,fourLines] at *
  by_cases hxx : x=0
  · subst x
    simp only [mul_zero,zero_mul,zero_add] at hx
    rcases mul_eq_zero.mp hx with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl ⟨rfl,h⟩
      · exact Or.inr (Or.inl ⟨rfl,h⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h⟩)))
  by_cases hyy : y=0
  · subst y
    simp only [mul_zero,zero_mul,add_zero,zero_add] at hy
    rcases mul_eq_zero.mp hy with h | h
    · have h := (mul_eq_zero.mp h).resolve_left hxx
      exact Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))))
  by_cases hzz : z=0
  · subst z
    simp only [mul_zero,zero_mul,add_zero] at hz
    have h := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hxx hyy)
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,h⟩))))
  have hsum := (mul_eq_zero.mp hf).resolve_left (mul_ne_zero (mul_ne_zero hxx hyy) hzz)
  have hlin := (mul_eq_zero.mp hx).resolve_left (mul_ne_zero hyy hzz)
  have hzero : x=0 := by linear_combination hlin-hsum
  exact (hxx hzero).elim

def k4NodeChart : Fin 6 → Fin 3 := ![2,1,0,1,0,0]
def k4NodeFirst : Fin 6 → ℤ := ![0,0,0,0,0,-1]
def k4NodeSecond : Fin 6 → ℤ := ![0,0,0,-1,-1,0]
def k4Chart (i : Fin 6) (u v : R) : R :=
  if k4NodeChart i=0 then k4Quartic 1 u v
  else if k4NodeChart i=1 then k4Quartic u 1 v else k4Quartic u v 1

def k4SpecialChart (i : Fin 6) (u v : R) : R :=
  if k4NodeChart i=0 then fourLines 1 u v
  else if k4NodeChart i=1 then fourLines u 1 v else fourLines u v 1

def k4SpecialDu (u v : R) : R := v*(1+2*u+v)
def k4SpecialDv (u v : R) : R := u*(1+u+2*v)
def k4SpecialHessian (u v : R) : R := 4*u*v-(1+2*u+2*v)^2

theorem k4_chart_uniform (i : Fin 6) (u v : R) :
    k4Chart i u v=u*v*(1+u+v)+7*(1+u^4+v^4) ∧
    k4SpecialChart i u v=u*v*(1+u+v) := by
  fin_cases i <;> norm_num [k4Chart,k4SpecialChart,k4NodeChart,k4Quartic,fourLines,Fin.ext_iff]
    <;> constructor <;> ring

theorem k4_special_derivatives (u v : R) :
    k4SpecialHessian u v=(2*v)*(2*u)-(1+2*u+2*v)^2 := by
  unfold k4SpecialHessian
  ring

theorem k4_six_node_certificates (i : Fin 6) :
    k4SpecialChart i (k4NodeFirst i:ZMod 7) (k4NodeSecond i:ZMod 7)=0 ∧
    k4SpecialDu (k4NodeFirst i:ZMod 7) (k4NodeSecond i:ZMod 7)=0 ∧
    k4SpecialDv (k4NodeFirst i:ZMod 7) (k4NodeSecond i:ZMod 7)=0 ∧
    k4SpecialHessian (k4NodeFirst i:ZMod 7) (k4NodeSecond i:ZMod 7)≠0 ∧
    k4Chart i (k4NodeFirst i:ZMod 49) (k4NodeSecond i:ZMod 49)≠0 := by
  rw [(k4_chart_uniform i _ _).2]
  rw [(k4_chart_uniform i _ _).1]
  fin_cases i <;> decide

def actualK4Polynomial : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 0*MvPolynomial.X 1*MvPolynomial.X 2*
    (MvPolynomial.X 0+MvPolynomial.X 1+MvPolynomial.X 2)+
    MvPolynomial.C 7*(MvPolynomial.X 0^4+MvPolynomial.X 1^4+MvPolynomial.X 2^4)

theorem actual_k4_partials (x y z : R) :
    MvPolynomial.eval ![x,y,z] actualK4Polynomial=k4Quartic x y z ∧
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 0 actualK4Polynomial)=k4Dx x y z ∧
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 1 actualK4Polynomial)=k4Dy x y z ∧
    MvPolynomial.eval ![x,y,z] (MvPolynomial.pderiv 2 actualK4Polynomial)=k4Dz x y z := by
  simp [actualK4Polynomial,k4Quartic,fourLines,k4Dx,k4Dy,k4Dz]
  constructor
  · ring
  constructor <;> ring

def actualSpecialChart : MvPolynomial (Fin 2) R :=
  MvPolynomial.X 0*MvPolynomial.X 1*(1+MvPolynomial.X 0+MvPolynomial.X 1)

theorem actual_special_derivatives (u v : R) :
    MvPolynomial.eval ![u,v] (MvPolynomial.pderiv 0 actualSpecialChart)=k4SpecialDu u v ∧
    MvPolynomial.eval ![u,v] (MvPolynomial.pderiv 1 actualSpecialChart)=k4SpecialDv u v ∧
    MvPolynomial.eval ![u,v] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 actualSpecialChart))=2*v ∧
    MvPolynomial.eval ![u,v] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 actualSpecialChart))=1+2*u+2*v ∧
    MvPolynomial.eval ![u,v] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 actualSpecialChart))=2*u := by
  simp [actualSpecialChart,k4SpecialDu,k4SpecialDv]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end ArithCoh.Parshin.IterationEighteen
