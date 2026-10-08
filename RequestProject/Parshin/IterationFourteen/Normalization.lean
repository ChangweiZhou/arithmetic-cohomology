import RequestProject.Parshin.IterationThirteen.Residue
import Mathlib.FieldTheory.Separable

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFourteen
open Polynomial
open IterationThirteen

variable {R : Type*} [CommRing R]
def radialA (w : R) : R := w^4+1
def radialB (w : R) : R := 4*w^3-w^2-w+4
def radialC (w : R) : R := 5*(w^2-w+1)
def radialQ (u w : R) : R := radialA w*u^2+radialB w*u+radialC w
def sextic (w : R) : R := -4*w^6+12*w^5-27*w^4+34*w^3-27*w^2+12*w-4
def evenSextic (v : R) : R := -(v^6+12*v^4+21*v^2+30)
def radialH (u w : R) : R := 2*radialA w*u+radialB w

theorem node_projection (u w : R) : node (1+u) (1+w*u) 1=u^2*radialQ u w := by
  unfold node radialQ radialA radialB radialC
  ring

theorem quadratic_discriminant (w : R) :
    radialB w^2-4*radialA w*radialC w=sextic w := by
  unfold radialA radialB radialC sextic
  ring

theorem double_cover_identity (u w : R) :
    radialH u w^2-sextic w=4*radialA w*radialQ u w := by
  unfold radialH radialQ radialA radialB radialC sextic
  ring

theorem double_cover_of_radial {u w : R} (hq : radialQ u w=0) :
    radialH u w^2=sextic w := by
  have h := double_cover_identity u w
  rw [hq,mul_zero] at h
  exact sub_eq_zero.mp h

/-- The inverse coordinate expressions on the open set where A is invertible.
This is an algebraic birational chart, not a constructed projective normalization. -/
def inverseRadial {K : Type*} [Field K] (w h : K) : K :=
  (h-radialB w)/(2*radialA w)

theorem radial_inverse {K : Type*} [Field K] (u w : K)
    (h2 : (2:K)≠0) (hA : radialA w≠0) : inverseRadial w (radialH u w)=u := by
  unfold inverseRadial radialH
  field_simp
  ring

theorem inverse_cover {K : Type*} [Field K] (w h : K)
    (h2 : (2:K)≠0) (hA : radialA w≠0) (hh : h^2=sextic w) :
    radialH (inverseRadial w h) w=h ∧ radialQ (inverseRadial w h) w=0 := by
  have hu : radialH (inverseRadial w h) w=h := by
    unfold radialH inverseRadial
    field_simp
    ring
  refine ⟨hu,?_⟩
  have heq := double_cover_identity (inverseRadial w h) w
  rw [hu,hh,sub_self] at heq
  have h4 : (4:K)≠0 := by convert mul_ne_zero h2 h2 using 1 <;> norm_num
  exact (mul_eq_zero.mp heq.symm).resolve_left (mul_ne_zero h4 hA)

theorem even_coordinate_identity {K : Type*} [Field K] [CharZero K] (v : K) :
    16*sextic ((v+1)/2)=evenSextic v := by
  unfold sextic evenSextic
  ring

theorem even_cover {K : Type*} [Field K] [CharZero K] {w h : K}
    (hh : h^2=sextic w) : (4*h)^2=evenSextic (2*w-1) := by
  have he := even_coordinate_identity (2*w-1)
  have hw : (2*w-1+1)/2=w := by ring
  rw [hw,← hh] at he
  linear_combination he

/-- These are the actual derivatives of the radial quadratic. -/
def radialQu (u w : R) : R := 2*radialA w*u+radialB w
def radialQw (u w : R) : R := 4*w^3*u^2+(12*w^2-2*w-1)*u+5*(2*w-1)

theorem actual_radial_derivatives (u w : R) :
    (derivative (radialQ (X:Polynomial R) (C w))).eval u=radialQu u w ∧
    (derivative (radialQ (C u) (X:Polynomial R))).eval w=radialQw u w := by
  unfold radialQ radialA radialB radialC radialQu radialQw
  simp [derivative_mul,derivative_pow]
  constructor <;> (try simp only [radialA,radialB]) <;> ring

theorem central_y_gradient (u w : R) :
    nodeDy (1+u) (1+w*u) 1=u*radialQw u w := by
  unfold nodeDy radialQw
  ring

theorem branch_remainder (w : R) :
    5*radialB w=5*(1-2*w)+radialC w*(4*w+3) := by
  unfold radialB radialC
  ring

theorem branch_residue_square_identity (w : R) :
    (5*(2*w-1))^2+75=20*radialC w := by
  unfold radialC
  ring

theorem branch_nonzero {K : Type*} [Field K] {w : K}
    (h3 : (3:K)≠0) (h5 : (5:K)≠0) (hc : radialC w=0) : radialB w≠0 := by
  intro hb
  have he := branch_remainder w
  rw [hb,hc] at he
  have hx : 1-2*w=0 := by
    have he' : (5:K)*(1-2*w)=0 := by linear_combination -he
    exact (mul_eq_zero.mp he').resolve_left h5
  have hz := branch_residue_square_identity w
  have hx' : 5*(2*w-1)=0 := by linear_combination -5*hx
  rw [hc,hx'] at hz
  have h75 : (75:K)=0 := by simpa using hz
  have he75 : (75:K)=3*5*5 := by ring
  rw [he75] at h75
  exact (mul_ne_zero (mul_ne_zero h3 h5) h5) h75

/-- Explicit integral Bezout polynomials; the right side has no primes
other than 2,3,5. This proves separability without a CAS discriminant oracle. -/
def sexticBezoutLeft (w : R) : R := -114-1236*w+1860*w^2-1248*w^3+624*w^4
def sexticBezoutRight (w : R) : R := 22-199*w+517*w^2-518*w^3+260*w^4-104*w^5

theorem sextic_bezout_polynomial :
    sexticBezoutLeft (X:Polynomial R)*sextic X+
      sexticBezoutRight X*(sextic X).derivative=C 720 := by
  unfold sexticBezoutLeft sexticBezoutRight sextic
  simp [derivative_mul,derivative_pow]
  have hc (n : ℕ) : C (n:R)=(n:Polynomial R) := map_natCast _ _
  norm_num only [Polynomial.C_ofNat,Polynomial.C_eq_natCast]
  ring

theorem sextic_separable {K : Type*} [Field K]
    (h720 : (720:K)≠0) : (sextic (X:Polynomial K)).Separable := by
  change IsCoprime _ _
  refine ⟨C ((720:K)⁻¹)*sexticBezoutLeft X,
    C ((720:K)⁻¹)*sexticBezoutRight X,?_⟩
  rw [mul_assoc,mul_assoc,← mul_add,sextic_bezout_polynomial,← map_mul]
  simp [h720]

theorem sextic_squarefree {K : Type*} [Field K]
    (h720 : (720:K)≠0) : Squarefree (sextic (X:Polynomial K)) :=
  (sextic_separable h720).squarefree

theorem sextic_squarefree_good_characteristic {K : Type*} [Field K]
    (h2 : (2:K)≠0) (h3 : (3:K)≠0) (h5 : (5:K)≠0) :
    Squarefree (sextic (X:Polynomial K)) := by
  apply sextic_squarefree
  have heq : (720:K)=2^4*3^2*5 := by ring
  rw [heq]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) h5

end ArithCoh.Parshin.IterationFourteen
