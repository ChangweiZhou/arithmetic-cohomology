module
public import RequestProject.Parshin.Ramification.K4
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Tactic.ComputeDegree

/-! # Explicit asymmetric pencil and its two elimination polynomials -/
set_option autoImplicit false
@[expose] public section
noncomputable section
open Polynomial
namespace ArithCoh.Parshin.K4Pencil
section Ring
variable {R : Type*} [CommRing R]
def infinityForm (x y z : R) := x*y*z*(x+y+z)
def perturbation (x y z : R) := x^4+2*y^4+3*z^4
def pencil (n x y z : R) := perturbation x y z+n*infinityForm x y z
def partialX (n x y z : R) := 4*x^3+n*y*z*(2*x+y+z)
def partialY (n x y z : R) := 8*y^3+n*x*z*(x+2*y+z)
def partialZ (n x y z : R) := 12*z^3+n*x*y*(x+y+2*z)
def a (y : R) := 2*y^4-3
def b (y : R) := 2*y^5+4*y^4-6*y-3
def U (y : R) := y*b y*(y-1)
def g₁ (x y : R) := x^4*(x+y+2)-3*(2*x+y+1)
def g₂ (x y : R) := 2*y^4*(x+y+2)-3*(x+2*y+1)
def q (y : R) := (24)*y^21+(104)*y^20+(128)*y^19+(64)*y^18+(-392)*y^17+(-968)*y^16+(-816)*y^15+(96)*y^14+(2040)*y^13+(2904)*y^12+(1404)*y^11+(-1404)*y^10+(-3780)*y^9+(-3564)*y^8+(-216)*y^7+(1836)*y^6+(2889)*y^5+(1431)*y^4+(-324)*y^3+(-648)*y^2+(-648)*y+(-162)
def D (n : R) := (15)*n^21+(3058)*n^20+(228984)*n^19+(8045632)*n^18+(141769728)*n^17+(1144192256)*n^16+(388104192)*n^15+(-60618571776)*n^14+(-341090500608)*n^13+(314914111488)*n^12+(6722974384128)*n^11+(3393309376512)*n^10+(-38681280774144)*n^9+(221194305404928)*n^8+(436257008123904)*n^7+(-3343941277581312)*n^6+(8816983743135744)*n^4+(-81757485618167808)*n^3+(-461689330549653504)
def DTail (n : R) := (15)*n^20+(3058)*n^19+(228984)*n^18+(8045632)*n^17+(141769728)*n^16+(1144192256)*n^15+(388104192)*n^14+(-60618571776)*n^13+(-341090500608)*n^12+(314914111488)*n^11+(6722974384128)*n^10+(3393309376512)*n^9+(-38681280774144)*n^8+(221194305404928)*n^7+(436257008123904)*n^6+(-3343941277581312)*n^5+(8816983743135744)*n^3+(-81757485618167808)*n^2

theorem pencil_euler (n x y z : R) :
    x*partialX n x y z+y*partialY n x y z+z*partialZ n x y z = 4*pencil n x y z := by
  unfold partialX partialY partialZ pencil perturbation infinityForm
  ring

theorem second_elimination (x y : R) : g₂ x y = a y*x+b y := by
  unfold g₂ a b
  ring

theorem coordinate_denominator_identity (y : R) : -b y+a y*(y+2) = 3*(y-1) := by
  unfold a b
  ring

theorem elimination_numerator (y : R) :
    -(b y)^5+a y*(y+2)*(b y)^4+6*(a y)^4*b y-3*(a y)^5*(y+1) = 6*q y := by
  unfold a b q
  ring

theorem D_zero : D (0:R) = -(2^46*3^8) := by unfold D; norm_num

theorem D_difference (n : R) : D n-D 0 = n*DTail n := by
  unfold D DTail
  ring

theorem asymmetric_node_values :
    perturbation (0:ℤ) 0 1 = 3 ∧ perturbation (0:ℤ) 1 0 = 2 ∧
    perturbation (0:ℤ) 1 (-1) = 5 ∧ perturbation (1:ℤ) 0 0 = 1 ∧
    perturbation (1:ℤ) 0 (-1) = 4 ∧ perturbation (1:ℤ) (-1) 0 = 3 := by
  norm_num [perturbation]

theorem symmetric_counterexample (x y z : R) :
    x^4+y^4+z^4-4*infinityForm x y z =
      (x+y+z)^4-4*(x+y+z)^2*(x*y+x*z+y*z)+2*(x*y+x*z+y*z)^2 := by
  unfold infinityForm
  ring

theorem tacnode_normal_form (u v : R) : u^4-4*u^2*v+2*v^2 = 2*(v-u^2)^2-u^4 := by ring
end Ring

def criticalPoly : ℤ[X] := q X
def parameterPoly : ℤ[X] := D X

theorem criticalPoly_natDegree : criticalPoly.natDegree = 21 := by unfold criticalPoly q; compute_degree!
theorem parameterPoly_natDegree : parameterPoly.natDegree = 21 := by unfold parameterPoly D; compute_degree!
theorem criticalPoly_leading : criticalPoly.leadingCoeff = 24 := by
  rw [← Polynomial.coeff_natDegree,criticalPoly_natDegree]
  unfold criticalPoly q
  compute_degree!
theorem parameterPoly_leading : parameterPoly.leadingCoeff = 15 := by
  rw [← Polynomial.coeff_natDegree,parameterPoly_natDegree]
  unfold parameterPoly D
  compute_degree!

theorem eval_parameterPoly (n : ℤ) : parameterPoly.eval n = D n := by simp [parameterPoly,D]
theorem eval_criticalPoly (y : ℤ) : criticalPoly.eval y = q y := by simp [criticalPoly,q]

section Field
variable {K : Type*} [Field K]
def Xcoord (y : K) := -b y/a y
def Ncoord (y : K) := 4*(a y)^2/U y

theorem elimination_rational {y : K} (ha : a y ≠ 0) :
    (a y)^5*g₁ (Xcoord y) y = 6*q y := by
  rw [← elimination_numerator]
  unfold g₁ Xcoord
  field_simp
  <;> ring

theorem parameter_formula {y : K} (ha : a y ≠ 0) (hy : y ≠ 0) (hb : b y ≠ 0) (h1 : y-1 ≠ 0) (h3 : (3:K) ≠ 0) :
    Ncoord y*(Xcoord y*y*(Xcoord y+y+2)) = -12 := by
  have hx : Xcoord y+y+2 = 3*(y-1)/a y := by
    unfold Xcoord
    field_simp [ha]
    linear_combination coordinate_denominator_identity y
  rw [hx]
  unfold Ncoord Xcoord U
  field_simp [ha,hy,hb,h1]
  <;> ring
end Field
end ArithCoh.Parshin.K4Pencil
