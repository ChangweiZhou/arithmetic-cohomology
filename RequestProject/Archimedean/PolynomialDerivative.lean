module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Formal polynomial partials are analytic derivatives

This module proves the algebra-to-analysis adapter for an actual multivariate
polynomial.  Its derivative is constructed from the evaluated formal partial
derivatives and coordinate projections.  Polynomial induction discharges the
analytic derivative assertion; it is not a field of an assumed chart structure.
The finite tuple result is the derivative of the actual polynomial equation map.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open scoped BigOperators

namespace ArithCoh.Archimedean

variable {𝕜 ι σ : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]

/-- The candidate Fréchet derivative, built from algebraic partial derivatives. -/
def polynomialFDeriv (p : MvPolynomial ι 𝕜) (z : ι → 𝕜) :
    (ι → 𝕜) →L[𝕜] 𝕜 :=
  ∑ i, eval z (pderiv i p) • ContinuousLinearMap.proj i

@[simp]
theorem polynomialFDeriv_apply (p : MvPolynomial ι 𝕜) (z v : ι → 𝕜) :
    polynomialFDeriv p z v = ∑ i, eval z (pderiv i p) * v i := by
  simp [polynomialFDeriv]

@[simp]
theorem polynomialFDeriv_C (c : 𝕜) (z : ι → 𝕜) :
    polynomialFDeriv (C c) z = 0 := by
  ext v
  simp [polynomialFDeriv_apply, pderiv_C]

@[simp]
theorem polynomialFDeriv_X (i : ι) (z : ι → 𝕜) :
    polynomialFDeriv (X i) z = ContinuousLinearMap.proj i := by
  classical
  ext v
  simp [polynomialFDeriv_apply, pderiv_X, Pi.single_apply, apply_ite]

theorem polynomialFDeriv_add (p q : MvPolynomial ι 𝕜) (z : ι → 𝕜) :
    polynomialFDeriv (p + q) z = polynomialFDeriv p z + polynomialFDeriv q z := by
  ext v
  simp [polynomialFDeriv_apply, add_mul, Finset.sum_add_distrib]

theorem polynomialFDeriv_mul (p q : MvPolynomial ι 𝕜) (z : ι → 𝕜) :
    polynomialFDeriv (p * q) z =
      eval z p • polynomialFDeriv q z + eval z q • polynomialFDeriv p z := by
  ext v
  simp only [polynomialFDeriv_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, pderiv_mul, map_add, map_mul,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ac_rfl

/-- Evaluation has the derivative obtained by evaluating its formal partials. -/
theorem hasFDerivAt_polynomialEval (p : MvPolynomial ι 𝕜) (z : ι → 𝕜) :
    HasFDerivAt (fun w : ι → 𝕜 => eval w p) (polynomialFDeriv p z) z := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      simpa only [eval_C, polynomialFDeriv_C] using hasFDerivAt_const (𝕜 := 𝕜) c z
  | add p q hp hq =>
      simpa only [map_add, polynomialFDeriv_add, Pi.add_apply] using hp.add hq
  | mul_X p i hp =>
      simpa only [map_mul, eval_X, polynomialFDeriv_mul, polynomialFDeriv_X,
        Pi.mul_apply] using hp.mul (hasFDerivAt_apply (𝕜 := 𝕜) i z)

/-- The actual Fréchet derivative equals the explicit algebraic formula. -/
theorem fderiv_polynomialEval (p : MvPolynomial ι 𝕜) (z : ι → 𝕜) :
    fderiv 𝕜 (fun w : ι → 𝕜 => eval w p) z = polynomialFDeriv p z :=
  (hasFDerivAt_polynomialEval p z).fderiv

/-- Evaluating the derivative on a coordinate vector recovers the formal partial. -/
@[simp]
theorem polynomialFDeriv_single [DecidableEq ι]
    (p : MvPolynomial ι 𝕜) (z : ι → 𝕜) (i : ι) :
    polynomialFDeriv p z (Pi.single i 1) = eval z (pderiv i p) := by
  simp [polynomialFDeriv_apply, Pi.single_apply]

variable [Fintype σ]

/-- The derivative of a finite tuple of polynomial equations. -/
def polynomialMapFDeriv (p : σ → MvPolynomial ι 𝕜) (z : ι → 𝕜) :
    (ι → 𝕜) →L[𝕜] (σ → 𝕜) :=
  ContinuousLinearMap.pi (fun j => polynomialFDeriv (p j) z)

@[simp]
theorem polynomialMapFDeriv_apply (p : σ → MvPolynomial ι 𝕜)
    (z v : ι → 𝕜) (j : σ) :
    polynomialMapFDeriv p z v j = ∑ i, eval z (pderiv i (p j)) * v i := by
  simp [polynomialMapFDeriv]

/-- The equation tuple is differentiated component by component. -/
theorem hasFDerivAt_polynomialMap (p : σ → MvPolynomial ι 𝕜) (z : ι → 𝕜) :
    HasFDerivAt (fun w : ι → 𝕜 => fun j => eval w (p j))
      (polynomialMapFDeriv p z) z := by
  exact hasFDerivAt_pi.mpr (fun j => hasFDerivAt_polynomialEval (p j) z)

@[simp]
theorem polynomialMapFDeriv_single [DecidableEq ι]
    (p : σ → MvPolynomial ι 𝕜) (z : ι → 𝕜) (i : ι) (j : σ) :
    polynomialMapFDeriv p z (Pi.single i 1) j = eval z (pderiv i (p j)) := by
  exact polynomialFDeriv_single (p j) z i

end ArithCoh.Archimedean
