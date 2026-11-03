import RequestProject.Parshin.IterationThirtyFour.LocalCharts
import RequestProject.Parshin.IterationThirtyThree.FamilyAlgebra
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyFour
open Polynomial ArithCoh.Parshin.IterationThirtyThree
variable {R : Type*} [CommRing R]
def planeDx (n b x y : R) := 2*n*(x-y^2)-4*x^3-2*b*x
def weightedDx (s x : R) := -2*(1-s)*x-4*s*x^3
def weightedJacobian (a s x w : R) (j : ℕ) := 2*a*w+s^j*weightedDx s x

theorem actual_plane_derivative (n b x y : R) :
    (planeEquation (C n) (C b) X (C y) (1:R[X])).derivative.eval x=planeDx n b x y := by
  simp [planeEquation,planeDx,derivative_pow]
  ring

theorem actual_weighted_derivatives (a s x y w : R) :
    (weightedEquation (C a) (C s) X (C y) (C w)).derivative.eval x=weightedDx s x ∧
    (weightedEquation (C a) (C s) (C x) (C y) X).derivative.eval w=2*a*w := by
  simp [weightedEquation,weightedDx,derivative_pow]
  constructor <;> ring

/-- Residue scaling derived from the actual coordinate and coefficient relations. -/
theorem residue_jacobian_identity {a s n b x y w : R} (j : ℕ)
    (ha : a=s^(2*j+1)*n) (hb : s*b=1-s) (hq : x-y^2=s^j*w) :
    s^(j+1)*planeDx n b x y=weightedJacobian a s x w j := by
  have he : s^(j+1)*s^j=s^(2*j+1) := by
    rw [← pow_add];congr 1;omega
  unfold planeDx weightedJacobian weightedDx
  rw [hq]
  calc
    _=2*n*w*(s^(j+1)*s^j)-4*s^(j+1)*x^3-2*s^(j+1)*b*x := by ring
    _=2*a*w-4*s^(j+1)*x^3-2*s^(j+1)*b*x := by rw [he,ha];ring
    _=_ := by rw [pow_succ];linear_combination -(2*s^j*x)*hb

theorem weighted_plane_equation {a s n b x y w : R} (j : ℕ)
    (ha : a=s^(2*j+1)*n) (hb : s*b=1-s) (hq : x-y^2=s^j*w) :
    weightedEquation a s x y w=s*planeEquation n b x y 1 := by
  have he : s*(s^j)^2=s^(2*j+1) := by
    rw [←pow_mul,←pow_succ']
    congr 1 <;> omega
  unfold weightedEquation planeEquation
  simp only [mul_one, one_pow]
  rw [hq,ha]
  linear_combination -(n*w^2)*he+(x^2)*hb

theorem hierarchy_residue_identity {K : Type*} [Field K] (s x y w : K)
    (hs : s≠0) (j : ℕ) (hq : x-y^2=s^j*w) :
    s^(j+1)*planeDx (hierarchyN (1/s) j) (1/s-1) x y=
      weightedJacobian (reciprocalN s j) s x w j := by
  apply residue_jacobian_identity j (reciprocal_hierarchy s hs j) _ hq
  field_simp

theorem hierarchy_weighted_equation {K : Type*} [Field K] (s x y w : K)
    (hs : s≠0) (j : ℕ) (hq : x-y^2=s^j*w) :
    weightedEquation (reciprocalN s j) s x y w=
      s*planeEquation (hierarchyN (1/s) j) (1/s-1) x y 1 := by
  apply weighted_plane_equation j (reciprocal_hierarchy s hs j) _ hq
  field_simp

def normalizedTailJacobian (a z u v : R) (j : ℕ) :=
    2*a*v-2*z^(4*j)*(1-z^4)*(u^2+z^(4*j)*v)-
      4*z^(4*j)*z^8*(u^2+z^(4*j)*v)^3

theorem tail_jacobian_factorization (a z u v : R) (k : ℕ) :
    weightedJacobian a (z^4) (tailX z u v k) (z^2*v) (k+1)=
      z^2*normalizedTailJacobian a z u v (k+1) := by
  unfold weightedJacobian weightedDx tailX normalizedTailJacobian
  rw [← pow_mul z 4 (k+1)]
  ring

theorem tail_jacobian_central (v u : R) (k : ℕ) :
    normalizedTailJacobian 1 0 u v (k+1)=2*v := by
  simp [normalizedTailJacobian,show 4*(k+1)≠0 by omega]

theorem fourth_root_residue_power (z : R) (j : ℕ) :
    (z^4)^(j+1)*z=z^(4*j+3)*z^2 := by
  rw [← pow_mul,← pow_succ,← pow_add]
  congr 1 <;> omega

theorem tail_residue_coefficient {K : Type*} [Field K] (z q : K) (j : ℕ)
    (hz : z≠0) (hq : q≠0) :
    (z^4)^(j+1)*z/(z^2*q)=z^(4*j+3)/q := by
  rw [fourth_root_residue_power]
  field_simp
theorem bridge_jacobian (y r : R) (j : ℕ) (hj : j≠0) :
    weightedJacobian 1 0 (y^2) (r*y^2) j=2*r*y^2 := by
  simp [weightedJacobian,hj]
  ring

theorem bridge_residue_coefficient {K : Type*} [Field K] [CharZero K]
    (y r : K) (j : ℕ) (hj : j≠0) (hy : y≠0) (hr : r≠0) :
    y/weightedJacobian 1 0 (y^2) (r*y^2) j=1/(2*r*y) := by
  rw [bridge_jacobian y r j hj]
  field_simp

end ArithCoh.Parshin.IterationThirtyFour
