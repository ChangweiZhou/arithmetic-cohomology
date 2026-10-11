import RequestProject.Parshin.IterationForty.QuarticAlgebra
import Mathlib.NumberTheory.Padics.PadicVal.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLB
open Polynomial ArithCoh.Parshin.IterationForty
variable {R : Type*} [CommRing R] [Nontrivial R]

def clusterPolynomial (r alpha beta d : R) : R[X] :=
  ((X-C r)^2-C d)*((X-C r)^2+C alpha*(X-C r)+C beta)

lemma centered_cluster (r beta d : R) :
    clusterPolynomial r (4*r) beta d =
    quartic (beta-d-6*r^2) (8*r^3-2*r*(beta+d))
      (-3*r^4+(beta+3*d)*r^2-beta*d) := by
  unfold clusterPolynomial quartic
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_neg]
  ring

/-- Actual mathlib discriminant of the centered quadratic cluster. -/
theorem centered_cluster_discriminant (r beta d : R) :
    (clusterPolynomial r (4*r) beta d).discr =
      4*d*((4*r)^2-4*beta)*((beta+d)^2-(4*r)^2*d)^2 := by
  rw [centered_cluster,quartic_discriminant]
  unfold quarticDiscriminant
  ring

lemma cluster_cubic_coefficient (r alpha beta d : R) :
    (clusterPolynomial r alpha beta d).coeff 3 = alpha-4*r := by
  have he : clusterPolynomial r alpha beta d =
      X^4+C (alpha-4*r)*X^3+C (6*r^2-3*alpha*r+beta-d)*X^2+
        C (-4*r^3+3*alpha*r^2-2*(beta-d)*r-alpha*d)*X+
        C (r^4-alpha*r^3+(beta-d)*r^2+alpha*d*r-beta*d) := by
    unfold clusterPolynomial
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_neg]
    ring
  rw [he]
  norm_num only [coeff_add,coeff_sub,coeff_C_mul,coeff_mul_X,coeff_C,coeff_X_pow,coeff_X]
  simp

/-- A factorization of the actual pencil gives the displayed discriminant.
Existence of the Hensel factorization remains separate. -/
theorem pencil_cluster_discriminant (t r alpha beta d : R)
    (hf : quartic 0 1 t=clusterPolynomial r alpha beta d) :
    256*t^3-27 = 4*d*(alpha^2-4*beta)*((beta+d)^2-alpha^2*d)^2 := by
  have hc := congrArg (fun f : R[X] => f.coeff 3) hf
  change (quartic 0 1 t).coeff 3=(clusterPolynomial r alpha beta d).coeff 3 at hc
  rw [cluster_cubic_coefficient] at hc
  norm_num [quartic,coeff_X] at hc
  have ha : alpha=4*r := by linear_combination -hc
  have hd := congrArg Polynomial.discr hf
  rw [pencil_discriminant,ha,centered_cluster_discriminant] at hd
  simpa [ha] using hd

/-- Actual resultant of the two monic quadratic factors. -/
theorem quadratic_cluster_resultant (alpha beta d : R) :
    resultant (X^2-C d) (X^2+C alpha*X+C beta) 2 2 =
      (beta+d)^2-alpha^2*d := by
  have hm : sylvester (X^2-C d) (X^2+C alpha*X+C beta) 2 2 =
      !![beta,0,-d,0;alpha,beta,0,-d;1,alpha,1,0;0,1,0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sylvester,Fin.addCases,Set.mem_Icc,coeff_C_mul_X,coeff_X]
  rw [resultant,hm]
  simp [Matrix.det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Fin.succAbove,Matrix.det_fin_three]
  ring

/-- Valuation transfer with all unit and nonzero hypotheses explicit. -/
theorem cluster_padic_valuation {p : ℕ} [Fact p.Prime]
    (alpha beta d Delta : ℚ) (hd : d≠0)
    (hquad : alpha^2-4*beta≠0)
    (hres : (beta+d)^2-alpha^2*d≠0)
    (h4 : padicValRat p 4=0)
    (hq : padicValRat p (alpha^2-4*beta)=0)
    (hr : padicValRat p ((beta+d)^2-alpha^2*d)=0)
    (hDelta : Delta=4*d*(alpha^2-4*beta)*((beta+d)^2-alpha^2*d)^2) :
    padicValRat p Delta=padicValRat p d := by
  rw [hDelta,padicValRat.mul (mul_ne_zero (mul_ne_zero (by norm_num) hd) hquad)
    (pow_ne_zero _ hres),padicValRat.mul (mul_ne_zero (by norm_num) hd) hquad,
    padicValRat.mul (by norm_num) hd,padicValRat.pow hres,h4,hq,hr]
  ring

end ArithCoh.Parshin.PicardXLB
