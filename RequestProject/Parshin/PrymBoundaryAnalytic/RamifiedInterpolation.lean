module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

/-!
# Explicit two-point interpolation and squared principal parts

This file proves polynomial algebra on an affine coordinate line. The two
sections are constructed, so evaluation rank is a conclusion. It does not
identify these polynomials with sections of `K tensor L` on a genus-two curve,
construct a square root of `O(p+q)`, or prove Riemann--Roch.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Polynomial

namespace ArithCoh.Parshin.PrymBoundaryAnalytic

variable {K : Type*} [Field K]

/-- The affine polynomial with values one at `p` and zero at `q`. -/
def interpolationPolynomial (p q : K) : K[X] :=
  C (p - q)⁻¹ * (X - C q)

theorem interpolationPolynomial_eval_left (p q : K) (hpq : p ≠ q) :
    (interpolationPolynomial p q).eval p = 1 := by
  simp [interpolationPolynomial, sub_ne_zero.mpr hpq]

theorem interpolationPolynomial_eval_right (p q : K) :
    (interpolationPolynomial p q).eval q = 0 := by
  simp [interpolationPolynomial]

/-- The two interpolation sections with freely chosen values. -/
def interpolatedSection (p q : K) (u : Fin 2 → K) : K[X] :=
  C (u 0) * interpolationPolynomial p q +
    C (u 1) * interpolationPolynomial q p

theorem interpolatedSection_evaluations (p q : K) (hpq : p ≠ q)
    (u : Fin 2 → K) :
    ![(interpolatedSection p q u).eval p,
      (interpolatedSection p q u).eval q] = u := by
  ext i
  fin_cases i <;>
    simp [interpolatedSection, interpolationPolynomial_eval_left p q hpq,
      interpolationPolynomial_eval_left q p hpq.symm,
      interpolationPolynomial_eval_right]

/-- Evaluation onto the two affine points is proved using explicit sections. -/
theorem two_point_polynomial_evaluation_surjective (p q : K) (hpq : p ≠ q) :
    Function.Surjective (fun F : K[X] => ![F.eval p, F.eval q]) := by
  intro u
  exact ⟨interpolatedSection p q u, interpolatedSection_evaluations p q hpq u⟩

/-- The three actual products of the two interpolation polynomials. -/
def squaredNumerator (p q : K) (u : Fin 3 → K) : K[X] :=
  C (u 0) * interpolationPolynomial p q ^ 2 +
    C (u 1) * (interpolationPolynomial p q * interpolationPolynomial q p) +
    C (u 2) * interpolationPolynomial q p ^ 2

/-- The leading simple-pole coefficients of `F / ((X-p)(X-q))`. -/
def twoPointPrincipalParts (p q : K) (F : K[X]) : Fin 2 → K :=
  ![F.eval p / (p - q), F.eval q / (q - p)]

theorem squaredNumerator_principalParts (p q : K) (hpq : p ≠ q)
    (u : Fin 3 → K) :
    twoPointPrincipalParts p q (squaredNumerator p q u) =
      ![u 0 / (p - q), u 2 / (q - p)] := by
  ext i
  fin_cases i <;>
    simp [twoPointPrincipalParts, squaredNumerator,
      interpolationPolynomial_eval_left p q hpq,
      interpolationPolynomial_eval_left q p hpq.symm,
      interpolationPolynomial_eval_right]

/-- The product principal-part matrix is computed, not postulated. -/
def squaredPrincipalPartMatrix (p q : K) : Matrix (Fin 2) (Fin 3) K :=
  !![(p - q)⁻¹, 0, 0;
     0, 0, (q - p)⁻¹]

theorem squaredPrincipalPartMatrix_mulVec (p q : K) (hpq : p ≠ q)
    (u : Fin 3 → K) :
    (squaredPrincipalPartMatrix p q).mulVec u =
      twoPointPrincipalParts p q (squaredNumerator p q u) := by
  rw [squaredNumerator_principalParts p q hpq]
  ext i
  fin_cases i <;>
    simp [squaredPrincipalPartMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      div_eq_mul_inv, mul_comm]

/-- A concrete right inverse formed only from the two squared sections. -/
def squaredPrincipalPartLift (p q : K) (v : Fin 2 → K) : Fin 3 → K :=
  ![(p - q) * v 0, 0, (q - p) * v 1]

theorem squaredPrincipalPartLift_identity (p q : K) (hpq : p ≠ q)
    (v : Fin 2 → K) :
    twoPointPrincipalParts p q
      (squaredNumerator p q (squaredPrincipalPartLift p q v)) = v := by
  rw [squaredNumerator_principalParts p q hpq]
  ext i
  fin_cases i <;>
    simp [squaredPrincipalPartLift, sub_ne_zero.mpr hpq,
      sub_ne_zero.mpr hpq.symm]

/-- The two squared sections generate both independent principal-part slots. -/
theorem squaredPrincipalPartMatrix_surjective (p q : K) (hpq : p ≠ q) :
    Function.Surjective (squaredPrincipalPartMatrix p q).mulVec := by
  intro v
  refine ⟨squaredPrincipalPartLift p q v, ?_⟩
  rw [squaredPrincipalPartMatrix_mulVec p q hpq,
    squaredPrincipalPartLift_identity p q hpq]

/-- Exactly the mixed product lies in the product map's kernel. -/
theorem squaredPrincipalPartMatrix_kernel (p q : K) (hpq : p ≠ q)
    (u : Fin 3 → K) :
    (squaredPrincipalPartMatrix p q).mulVec u = 0 ↔ u 0 = 0 ∧ u 2 = 0 := by
  rw [squaredPrincipalPartMatrix_mulVec p q hpq,
    squaredNumerator_principalParts p q hpq]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simpa [sub_ne_zero.mpr hpq, sub_ne_zero.mpr hpq.symm] using And.intro h0 h1
  · rintro ⟨h0, h2⟩
    simp [h0, h2]

end ArithCoh.Parshin.PrymBoundaryAnalytic
