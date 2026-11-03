import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.SaturationStress
variable {R : Type*} [CommRing R]

-- A doubled r2-coordinate avoids division over a general coefficient ring.
def sliceIntegral (k3 k4 rho l3 l4 r2 u1 u2 u3 u4 h : R) :=
  u1*(2*h^2+r2-k3*l3^2-k4*l4^2)^2+u2*(2*h^2+r2)^2+
  4*u3*(l3*h+k4*l4*rho)^2+4*u4*(l4*h-k3*l3*rho)^2

theorem slice_expansion (k3 k4 rho l3 l4 r2 u1 u2 u3 u4 h : R) :
    sliceIntegral k3 k4 rho l3 l4 r2 u1 u2 u3 u4 h=
    4*(u1+u2)*h^4+
    (4*u1*(r2-k3*l3^2-k4*l4^2)+4*u2*r2+4*u3*l3^2+4*u4*l4^2)*h^2+
    8*rho*l3*l4*(u3*k4-u4*k3)*h+
    u1*(r2-k3*l3^2-k4*l4^2)^2+u2*r2^2+
      4*u3*k4^2*l4^2*rho^2+4*u4*k3^2*l3^2*rho^2 := by
  unfold sliceIntegral
  ring

open Polynomial
/-- Extract the exact missing cubic and linear coefficients of a square,
using the polynomial coefficient map rather than a numeric fit. -/
theorem square_coefficients (a b e f4 f2 f1 f0 : R)
    (h : C f4*X^4+C f2*X^2+C f1*X+C f0=
      (C a*X^2+C b*X+C e)^2) : 2*a*b=0 ∧ f1=2*b*e := by
  have hs : (C a*X^2+C b*X+C e)^2=
      C (a^2)*X^4+C (2*a*b)*X^3+C (b^2+2*a*e)*X^2+
      C (2*b*e)*X+C (e^2) := by
    simp only [map_add,map_mul,map_pow,map_ofNat]
    ring
  rw [hs] at h
  have h3 := congrArg (fun p : Polynomial R => p.coeff 3) h
  have h1 := congrArg (fun p : Polynomial R => p.coeff 1) h
  simp only [← C_pow, ← C_mul, ← C_add] at h3 h1
  norm_num only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C] at h3 h1
  simp only [if_true,if_false,zero_add,add_zero] at h3 h1
  exact ⟨h3.symm,h1⟩

/-- The vanishing cubic coefficient of the slice forces the middle
coefficient of any square root to vanish. -/
theorem coefficient_obstruction [IsDomain R] [CharZero R]
    (a b e rho l3 l4 D : R) (ha : a ≠ 0) (hr : rho ≠ 0)
    (h3 : l3 ≠ 0) (h4 : l4 ≠ 0) (hcubic : 2*a*b=0)
    (hlinear : 8*rho*l3*l4*D=2*b*e) : D=0 := by
  have htwo : (2:R) ≠ 0 := by norm_num
  have height : (8:R) ≠ 0 := by norm_num
  have hb : b=0 := (mul_eq_zero.mp hcubic).resolve_left (mul_ne_zero htwo ha)
  rw [hb] at hlinear
  simp only [mul_zero,zero_mul] at hlinear
  exact (mul_eq_zero.mp hlinear).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero height hr) h3) h4)

/-- A Rabinowitsch nondegeneracy gate cannot admit this coefficient solution. -/
theorem saturated_slice_empty [IsDomain R] [CharZero R]
    (a b e rho l3 l4 D v rest : R) (ha : a ≠ 0) (hr : rho ≠ 0)
    (h3 : l3 ≠ 0) (h4 : l4 ≠ 0) (hcubic : 2*a*b=0)
    (hlinear : 8*rho*l3*l4*D=2*b*e) : v*D*rest ≠ 1 := by
  have hd := coefficient_obstruction a b e rho l3 l4 D ha hr h3 h4 hcubic hlinear
  simp [hd]

/-- Exact ideal-membership certificate: the saturated coefficient ideal
contains 8, hence is the unit ideal in characteristic zero. -/
theorem elimination_certificate (a b e rho l3 l4 D v : R) :
    v*(a*(8*rho*l3*l4*D-2*b*e)+e*(2*a*b))-
      8*(v*a*rho*l3*l4*D-1)=8 := by ring

theorem saturated_coefficient_system_impossible [CharZero R]
    (a b e rho l3 l4 D v : R) (h3 : 2*a*b=0)
    (h1 : 8*rho*l3*l4*D-2*b*e=0)
    (hgate : v*a*rho*l3*l4*D-1=0) : False := by
  have h := elimination_certificate a b e rho l3 l4 D v
  rw [h3,h1,hgate] at h
  have hn : (8:R) ≠ 0 := by norm_num
  apply hn
  simpa using h.symm

/-- The full two-variable polynomial identity underlying Veronese relations. -/
theorem veronese_relation (x y : R) : x^2*y^2-(x*y)^2=0 := by ring

def Q : Matrix (Fin 4) (Fin 4) R :=
  !![0,0,0,0; 0,0,0,1; 0,0,-2,0; 0,1,0,0]
def M (A B C k : R) : Matrix (Fin 4) (Fin 4) R :=
  !![2*A,0,0,B; 0,0,0,k; 0,0,-2*k,0; B,k,0,2*C]
def critical (A B C : R) : Matrix (Fin 4) (Fin 4) R :=
  !![-2*A,0,0,-B; 0,0,0,0; 0,0,0,0; -B,0,0,-2*C]

theorem critical_pencil_member (A B C k : R) :
    k • Q-M A B C k=critical A B C := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Q,M,critical] <;> ring

theorem critical_two_zero_columns (A B C : R) :
    (∀ i, critical A B C i 1=0) ∧ (∀ i, critical A B C i 2=0) := by
  constructor <;> intro i <;> fin_cases i <;> simp [critical]

theorem critical_minor (A B C : R) :
    critical A B C 0 0*critical A B C 3 3-
    critical A B C 0 3*critical A B C 3 0=4*A*C-B^2 := by
  simp [critical]
  ring

theorem critical_minor_nonzero (A B C : R) (h : 4*A*C-B^2 ≠ 0) :
    critical A B C 0 0*critical A B C 3 3-
    critical A B C 0 3*critical A B C 3 0 ≠ 0 := by
  rwa [critical_minor]

theorem eigenvalue_difference {K : Type*} [Field K] (t0 t5 ti tj : K)
    (hi : t0-ti ≠ 0) (hj : t0-tj ≠ 0) :
    (t5-ti)/(t0-ti)-(t5-tj)/(t0-tj)=
      (t5-t0)*(ti-tj)/((t0-ti)*(t0-tj)) := by
  field_simp
  <;> ring

theorem eigenvalues_distinct {K : Type*} [Field K] (t0 t5 ti tj : K)
    (hi : t0-ti ≠ 0) (hj : t0-tj ≠ 0)
    (h05 : t5-t0 ≠ 0) (hij : ti-tj ≠ 0) :
    (t5-ti)/(t0-ti) ≠ (t5-tj)/(t0-tj) := by
  intro he
  have hd := eigenvalue_difference t0 t5 ti tj hi hj
  rw [he,sub_self] at hd
  exact (div_ne_zero (mul_ne_zero h05 hij) (mul_ne_zero hi hj)) hd.symm
end ArithCoh.Parshin.SaturationStress
#print axioms ArithCoh.Parshin.SaturationStress.slice_expansion
#print axioms ArithCoh.Parshin.SaturationStress.coefficient_obstruction
#print axioms ArithCoh.Parshin.SaturationStress.saturated_slice_empty
#print axioms ArithCoh.Parshin.SaturationStress.veronese_relation
#print axioms ArithCoh.Parshin.SaturationStress.critical_pencil_member
#print axioms ArithCoh.Parshin.SaturationStress.critical_two_zero_columns
#print axioms ArithCoh.Parshin.SaturationStress.critical_minor
#print axioms ArithCoh.Parshin.SaturationStress.critical_minor_nonzero
#print axioms ArithCoh.Parshin.SaturationStress.eigenvalue_difference
#print axioms ArithCoh.Parshin.SaturationStress.eigenvalues_distinct

#print axioms ArithCoh.Parshin.SaturationStress.elimination_certificate
#print axioms ArithCoh.Parshin.SaturationStress.saturated_coefficient_system_impossible

#print axioms ArithCoh.Parshin.SaturationStress.square_coefficients
