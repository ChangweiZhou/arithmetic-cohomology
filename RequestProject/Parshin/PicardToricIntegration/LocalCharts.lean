import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-! Jacobian certificates on the finite tail, main branch points and infinity.
Coverage by charts and the actual smooth Scheme are separate geometric obligations. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardToricIntegration
open MvPolynomial
variable {R : Type*} [CommRing R]

def tailEquation (beta : R) : MvPolynomial (Fin 2) R := X 1^3-C beta*(X 0^2-1)
lemma tail_partials (beta : R) :
    pderiv 0 (tailEquation beta)= -2*C beta*X 0 ∧
    pderiv 1 (tailEquation beta)=3*X 1^2 := by
  constructor <;> simp [tailEquation,pderiv_mul,pderiv_pow,pderiv_X] <;> ring

/-- A Bezout identity puts one in the actual tail Jacobian ideal in tame characteristic. -/
theorem tail_jacobian_top (beta two three : Rˣ) (h2 : (two:R)=2) (h3 : (three:R)=3) :
    Ideal.span ({tailEquation (beta:R),pderiv 0 (tailEquation (beta:R)),
      pderiv 1 (tailEquation (beta:R))}:Set (MvPolynomial (Fin 2) R))=⊤ := by
  let I := Ideal.span ({tailEquation (beta:R),pderiv 0 (tailEquation (beta:R)),
      pderiv 1 (tailEquation (beta:R))}:Set (MvPolynomial (Fin 2) R))
  have hp : tailEquation (beta:R) ∈ I := Ideal.subset_span (by simp)
  have hx : pderiv 0 (tailEquation (beta:R)) ∈ I := Ideal.subset_span (by simp)
  have hy : pderiv 1 (tailEquation (beta:R)) ∈ I := Ideal.subset_span (by simp)
  have hi : tailEquation (beta:R)-C (↑(two⁻¹):R)*X 0*pderiv 0 (tailEquation (beta:R))-
      C (↑(three⁻¹):R)*X 1*pderiv 1 (tailEquation (beta:R))=C (beta:R) := by
    have htwo : (2:MvPolynomial (Fin 2) R)*C (↑(two⁻¹):R)=1 := by
      rw [←show C (2:R)=(2:MvPolynomial (Fin 2) R) from map_ofNat C 2,←h2,←map_mul];simp
    have hthree : (3:MvPolynomial (Fin 2) R)*C (↑(three⁻¹):R)=1 := by
      rw [←show C (3:R)=(3:MvPolynomial (Fin 2) R) from map_ofNat C 3,←h3,←map_mul];simp
    rw [(tail_partials (beta:R)).1,(tail_partials (beta:R)).2]
    unfold tailEquation
    linear_combination C (beta:R)*X 0^2*htwo-X 1^3*hthree
  have hb : C (beta:R) ∈ I := hi ▸ I.sub_mem (I.sub_mem hp (I.mul_mem_left _ hx)) (I.mul_mem_left _ hy)
  have hone : (1:MvPolynomial (Fin 2) R) ∈ I := by
    have h := I.mul_mem_left (C (↑(beta⁻¹):R)) hb
    simpa only [←map_mul,Units.inv_mul,map_one] using h
  exact (Ideal.eq_top_iff_one _).mpr hone

variable {K : Type*} [Field K]
def mainBranch (alpha beta z : K) : K := z^2+alpha*z+beta
lemma branch_root_nonzero (alpha beta z : K) (hb : beta≠0) (hr : mainBranch alpha beta z=0) : z≠0 := by
  intro hz
  subst z
  simp [mainBranch] at hr
  exact hb hr
lemma branch_derivative_nonzero (alpha beta z : K)
    (hd : alpha^2-4*beta≠0) (hr : mainBranch alpha beta z=0) : 2*z+alpha≠0 := by
  intro hz
  apply hd
  change z^2+alpha*z+beta=0 at hr
  linear_combination (2*z+alpha)*hz-4*hr
lemma main_branch_jacobian_nonzero (alpha beta z : K) (hb : beta≠0)
    (hd : alpha^2-4*beta≠0) (hr : mainBranch alpha beta z=0) :
    -(z^2*(2*z+alpha))≠0 := by
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (branch_root_nonzero alpha beta z hb hr))
    (branch_derivative_nonzero alpha beta z hd hr))

def picardProjective (t : R) : MvPolynomial (Fin 3) R :=
  X 1^3*X 2-X 0^4-X 0*X 2^3-C t*X 2^4
lemma infinity_partial (t : R) : eval ![0,1,0] (pderiv 2 (picardProjective t))=1 := by
  simp [picardProjective,pderiv_mul,pderiv_pow,pderiv_X]
end ArithCoh.Parshin.PicardToricIntegration
