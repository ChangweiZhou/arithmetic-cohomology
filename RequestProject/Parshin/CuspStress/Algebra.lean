import Mathlib.Tactic
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Exact polynomial certificates for the cusp pencil from T1.  These statements
concern its actual equations; they do not construct a stable model or a Hodge
lattice.  In particular no stable thickness or arithmetic height is inferred
from a plane singularity or from a binary-quartic invariant. -/

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.CuspStress
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

def binary (x z : K) : K := (x^2+2*z^2)*(x^2-8*x*z-2*z^2)
def conic (x y z : K) : K := x*z-y^2
def plane (s x y z : K) : K := (conic x y z)^2-s*binary x z
def f (x : K) : K := x^4-8*x^3-16*x-4
def fp (x : K) : K := 4*x^3-24*x^2-16
def h (s x : K) : K := x^2-s*f x
def hp (s x : K) : K := 2*x-s*fp x
def critical (x : K) : K := x^2-2*x-2

lemma binary_expansion (x z : K) :
    binary x z=x^4-8*x^3*z-16*x*z^3-4*z^4 := by
  unfold binary
  ring

lemma binary_affine (x : K) : binary x 1=f x := by
  rw [binary_expansion]
  simp [f]

def fPoly : K[X] := X^4-C 8*X^3-C 16*X-C 4
def hPoly (s : K) : K[X] := X^2-C s*fPoly
def branchPoly : K[X] := X^8-C 8*X^6-C 16*X^2-C 4

lemma fPoly_eval (x : K) : fPoly.eval x=f x := by simp [fPoly,f]
lemma fPoly_derivative (x : K) : fPoly.derivative.eval x=fp x := by
  simp [fPoly,fp,derivative_mul,derivative_pow]
  ring
lemma hPoly_eval (s x : K) : (hPoly s).eval x=h s x := by
  simp [hPoly,h,fPoly_eval]
lemma hPoly_derivative (s x : K) : (hPoly s).derivative.eval x=hp s x := by
  simp [hPoly,hp,derivative_mul,derivative_pow,fPoly_derivative]
lemma branchPoly_eval (y : K) : branchPoly.eval y=binary (y^2) 1 := by
  rw [binary_affine]
  simp [branchPoly,f]
  ring
lemma branchPoly_derivative (y : K) :
    branchPoly.derivative.eval y=2*y*fp (y^2) := by
  simp [branchPoly,fp,derivative_mul,derivative_pow]
  ring

def bezoutF (x : K) : K := -8*x^2+52*x-20
def bezoutFp (x : K) : K := 2*x^3-17*x^2+7*x-22

/-- Integral Bezout certificate.  Its only prime denominators are 2 and 3. -/
lemma binary_bezout (x : K) : bezoutF x*f x+bezoutFp x*fp x=432 := by
  unfold bezoutF bezoutFp f fp
  ring

lemma binary_no_repeated_root (x : K) : ¬(f x=0 ∧ fp x=0) := by
  rintro ⟨hf,hfp⟩
  have hc := binary_bezout x
  rw [hf,hfp] at hc
  norm_num at hc

def branchBezoutF : K[X] :=
  2*(-8*X^4+52*X^2-20)*X^2*(X^6-8*X^4-16)-864
def branchBezoutD : K[X] :=
  X*(X^6-8*X^4-16)*(2*X^6-17*X^4+7*X^2-22)

omit [CharZero K] in
lemma branch_integral_bezout :
    branchBezoutF*branchPoly+branchBezoutD*branchPoly.derivative=(3456 : K[X]) := by
  unfold branchBezoutF branchBezoutD branchPoly
  simp only [C_ofNat,derivative_sub,derivative_mul,derivative_pow,derivative_X,
    derivative_ofNat]
  norm_num
  simp only [C_ofNat]
  ring

omit [CharZero K] in
/-- The octic Bezout certificate also works in positive characteristic whenever
its explicit integer constant remains nonzero. -/
theorem branch_separable_of_3456_ne_zero (hc : (3456 : K)≠0) :
    (branchPoly : K[X]).Separable := by
  refine ⟨C ((3456 : K)⁻¹)*branchBezoutF,
    C ((3456 : K)⁻¹)*branchBezoutD,?_⟩
  calc
    (C ((3456 : K)⁻¹)*branchBezoutF)*branchPoly+
      (C ((3456 : K)⁻¹)*branchBezoutD)*branchPoly.derivative =
      C ((3456 : K)⁻¹)*(branchBezoutF*branchPoly+
        branchBezoutD*branchPoly.derivative) := by ring
    _ = C ((3456 : K)⁻¹)*(3456 : K[X]) := by rw [branch_integral_bezout]
    _ = 1 := by
      rw [show (3456 : K[X])=C (3456 : K) by rw [C_ofNat],←C_mul]
      rw [inv_mul_cancel₀ hc,C_1]

/-- The actual octic obtained by restricting to the conic is separable. -/
theorem branch_separable : (branchPoly : K[X]).Separable :=
  branch_separable_of_3456_ne_zero (by norm_num)

lemma branch_natDegree : (branchPoly : K[X]).natDegree=8 := by
  unfold branchPoly
  compute_degree!

/-- These are the eight distinct roots of the actual conic branch polynomial,
rather than a census supplied as an input. -/
theorem branch_eight_distinct [IsAlgClosed K] :
    (branchPoly : K[X]).roots.Nodup ∧ (branchPoly : K[X]).roots.card=8 := by
  exact ⟨Polynomial.nodup_roots branch_separable,
    (IsAlgClosed.card_roots_eq_natDegree (p := (branchPoly : K[X]))).trans branch_natDegree⟩

/-- The critical-point equation has a square factor.  This identity is the
reason every nonzero singular parameter produces a triple root, not two nodes. -/
lemma critical_identity (s x : K) : x*hp s x-2*h s x= -2*s*(critical x)^2 := by
  unfold hp h f fp critical
  ring

lemma f_remainder (x : K) :
    f x=(x^2-6*x-10)*critical x-24*(2*x+1) := by
  unfold f critical
  ring
lemma fp_remainder (x : K) : fp x=(4*x-16)*critical x-24*(x+2) := by
  unfold fp critical
  ring

lemma root_parameter (s x : K) (hh : h s x=0) (hd : hp s x=0)
    (hc : critical x=0) : 36*s=1-x := by
  have hr : 12*s*(x-1)+1=0 := by
    dsimp [h,hp] at hh hd
    rw [f_remainder] at hh
    rw [fp_remainder] at hd
    rw [hc] at hh hd
    dsimp [critical] at hc
    linear_combination (hh-hd-hc)/2
  dsimp [critical] at hc
  linear_combination (x-1)*hr-12*s*hc

lemma critical_roots (s x : K) (hs : s≠0) :
    (h s x=0 ∧ hp s x=0) ↔ (critical x=0 ∧ 36*s=1-x) := by
  constructor
  · rintro ⟨hh,hd⟩
    have hi := critical_identity s x
    rw [hh,hd] at hi
    have hc2 : (critical x)^2=0 := by
      have hm : (-2*s)*(critical x)^2=0 := by simpa using hi.symm
      exact (mul_eq_zero.mp hm).resolve_left
        (mul_ne_zero (by norm_num) hs)
    have hc := eq_zero_of_pow_eq_zero hc2
    exact ⟨hc,root_parameter s x hh hd hc⟩
  · rintro ⟨hc,hsx⟩
    have hsx' : s*x=s-1/12 := by
      dsimp [critical] at hc
      linear_combination (x-1)/36*hsx-1/36*hc
    dsimp [h,hp]
    rw [f_remainder,fp_remainder,hc]
    constructor
    · dsimp [critical] at hc
      linear_combination hc+48*hsx'+2*hsx
    · linear_combination 24*hsx'+2*hsx

lemma singular_parameter (s x : K) (hc : critical x=0) (hs : 36*s=1-x) :
    432*s^2=1 := by
  dsimp [critical] at hc
  linear_combination (36*s+1-x)/3*hs+1/3*hc

/-- Exact factorization at either critical root. -/
theorem triple_root_factorization (s beta x : K)
    (hb : critical beta=0) (hs : 36*s=1-beta) :
    h s x= -s*(x-beta)^3*(x-(8-3*beta)) := by
  have hb2 : beta^2=2*beta+2 := by dsimp [critical] at hb; linear_combination hb
  have hb3 : beta^3=6*beta+4 := by
    linear_combination beta*hb2+2*hb2
  have hb4 : beta^4=16*beta+12 := by
    linear_combination beta*hb3+6*hb2
  have hsx : s*beta=s-1/12 := by
    dsimp [critical] at hb
    linear_combination (beta-1)/36*hs-1/36*hb
  calc
    h s x = -s*x^4+8*s*x^3+x^2+16*s*x+4*s := by unfold h f; ring
    _ = -s*x^4+8*s*x^3+s*(6*beta^2-24*beta)*x^2+
        s*(24*beta^2-8*beta^3)*x+s*(3*beta^4-8*beta^3) := by
      rw [hb2,hb3,hb4]
      linear_combination 12*x^2*hsx
    _ = -s*(x-beta)^3*(x-(8-3*beta)) := by ring

lemma simple_remaining_root (beta : K) (hb : critical beta=0) :
    (8-3*beta)≠beta := by
  intro he
  have hb2 : beta=2 := by linear_combination -he/4
  subst beta
  norm_num [critical] at hb

/-- Binary-quartic invariants, in the explicitly specified coefficient
convention.  Identifying them with a geometric elliptic j-invariant is separate. -/
def binaryI (a b c d e : K) : K := 12*a*e-3*b*d+c^2
def binaryJ (a b c d e : K) : K :=
  72*a*c*e+9*b*c*d-27*a*d^2-27*b^2*e-2*c^3
lemma cusp_binary_invariants :
    binaryI (1 : K) (-8) 0 (-16) (-4)= -432 ∧
    binaryJ (1 : K) (-8) 0 (-16) (-4)=0 := by
  norm_num [binaryI,binaryJ]

lemma binary_coordinate_symmetry (x z : K) : binary (-2*z) x= -4*binary x z := by
  unfold binary
  ring

/-- The explicit coordinate transformation gives the scalar-equivalent
equation.  Thus the four a-values cannot be counted as independent moduli points. -/
theorem plane_coordinate_symmetry (a i r x y z : K)
    (hi : i^2= -1) (hr : r^2= -2) :
    plane ((i*a)^2) (-2*z) (r*y) x=4*plane (a^2) x y z := by
  unfold plane conic
  rw [mul_pow,mul_pow,hi,hr,binary_coordinate_symmetry]
  ring

end ArithCoh.Parshin.CuspStress
