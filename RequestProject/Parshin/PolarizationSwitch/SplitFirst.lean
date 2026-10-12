import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Exact equations of the newly constructed split-first Prym factor.
The admissible-Prym and polarized-gluing theorems are external geometric inputs.
This module does not identify an abstract torsion label with a Jacobian map.
-/

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PolarizationSwitch.SplitFirst

variable {K : Type*} [Field K] [CharZero K]

def branchQuartic (x z : K) : K :=
  (z+16)*x^4+8*(z-4)*x^3-48*x^2+16*(z+4)*x-4*z+64

def genusTwoSextic (x z v : K) : K :=
  v*((z-4)*x+8)*(4*x+z+4)*branchQuartic x z

theorem cleared_genus_two_equation (x z v : K) (hz : z-4 ≠ 0) :
    genusTwoSextic x z v =
      4*v*(z-4)*(x+8/(z-4))*(x+(z+4)/4)*branchQuartic x z := by
  unfold genusTwoSextic
  field_simp
  ring

omit [CharZero K] in
theorem rational_branch_one (z v : K) (hz : z-4 ≠ 0) :
    genusTwoSextic (-8/(z-4)) z v = 0 := by
  unfold genusTwoSextic
  have hf : (z-4)*(-8/(z-4))+8 = 0 := by field_simp; ring
  rw [hf]
  ring

theorem rational_branch_two (z v : K) :
    genusTwoSextic (-(z+4)/4) z v = 0 := by
  unfold genusTwoSextic
  have hf : 4*(-(z+4)/4)+z+4 = 0 := by ring
  rw [hf]
  ring

omit [CharZero K] in
/-- The quadratic factor's discriminant is a square already in the cubic field. -/
theorem quadratic_factor_discriminant (z : K) :
    (z^2+16)^2-128*(z-4)*(z+4) = (z^2-48)^2 := by
  ring

omit [CharZero K] in
/-- The monic quartic resolvent after multiplication by (z+16)^3. -/
theorem quartic_resolvent_factorization (x z : K) :
    ((z+16)*x-80)*(((z+16)*x+64)^2+(12*z)^2) =
      (z+16)^3*x^3+48*(z+16)^2*x^2+
      (144*z^2-6144)*(z+16)*x-80*(144*z^2+4096) := by
  ring

omit [CharZero K] in
/-- The two nonrational resolvent roots split after adjoining i. -/
theorem resolvent_quadratic_splits (w z i : K) (hi : i^2 = -1) :
    (w+64)^2+(12*z)^2 = (w+64-12*i*z)*(w+64+12*i*z) := by
  linear_combination (144*z^2)*hi

def limitQuartic (x y z h g : K) : K :=
  2*x^4-2*h*y^4+2*(h-1)^2*z^4+
    2*(h-1)*(2*g-1)*x^2*y^2+2*(h+1)*x^2*z^2+
    (h^2-1)*(2*g-1)*y^2*z^2

theorem limit_quartic_squared_coordinate_form (x y z h g : K) :
    limitQuartic x y z h g =
      x^2*(2*x^2+(h-1)*(2*g-1)*y^2+(h+1)*z^2)+
      y^2*((h-1)*(2*g-1)*x^2-2*h*y^2+
        ((h^2-1)*(2*g-1)/2)*z^2)+
      z^2*((h+1)*x^2+((h^2-1)*(2*g-1)/2)*y^2+2*(h-1)^2*z^2) := by
  unfold limitQuartic
  ring

theorem limit_minor_xy (h g : K) (hh : h^2-h+1/16 = 0)
    (hg : g^2-g+1 = 0) :
    -4*h-((h-1)*(2*g-1))^2 = (45-112*h)/16 := by
  linear_combination 3*hh-4*(h-1)^2*hg

theorem limit_minor_xz (h : K) (hh : h^2-h+1/16 = 0) :
    4*(h-1)^2-(h+1)^2 = (45-112*h)/16 := by
  linear_combination 3*hh

theorem limit_minor_norm (h : K) (hh : h^2-h+1/16 = 0) :
    ((45-112*h)/16)*((45-112*(1-h))/16) = -2231/256 := by
  linear_combination -49*hh

theorem limit_minor_nonzero (h : K) (hh : h^2-h+1/16 = 0) :
    (45-112*h)/16 ≠ 0 := by
  intro he
  have hn := limit_minor_norm h hh
  rw [he, zero_mul] at hn
  norm_num at hn

omit [CharZero K] in
/-- The literal completion used to construct the new local stable models. -/
theorem double_conic_completion (a x h₂ h₄ : K) :
    (2*a*x^2+h₂)^2-(h₂^2-4*a*h₄) =
      4*a*(a*x^4+h₂*x^2+h₄) := by
  ring

/-- In the canonical chart c*X²+b*Y²+d*YZ+e*Z²=a*U, the first five
quadratic basis vectors are XY,XZ,Y²,YZ,Z² and the last input is X².
The output basis replaces X² by U. This is the resulting six-dimensional
Petri matrix; using it for the stable curve also requires the lattice
identification from adjunction on the weighted complete intersection. -/
def localPetriMatrix (c a b d e : K) :
    Matrix (Fin 5 ⊕ Fin 1) (Fin 5 ⊕ Fin 1) K :=
  Matrix.fromBlocks 1
    (fun i _ => if i = 2 then -b/c else if i = 3 then -d/c
      else if i = 4 then -e/c else 0)
    0 (Matrix.diagonal (fun _ : Fin 1 => a/c))

omit [CharZero K] in
theorem localPetriMatrix_det (c a b d e : K) :
    (localPetriMatrix c a b d e).det = a/c := by
  simp [localPetriMatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]

omit [CharZero K] in
theorem localPetriMatrix_det_unit_coefficient (c a b d e : K) (hc : c ≠ 0) :
    c*(localPetriMatrix c a b d e).det = a := by
  rw [localPetriMatrix_det]
  field_simp

end ArithCoh.Parshin.PolarizationSwitch.SplitFirst
