import RequestProject.Deligne.MonogenicOmega
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Euler's trace formula for monogenic algebras (worker D, MG3)

* `repr_eq_ell_mul_eps`: Euler's dual basis computes coordinates, `coordⱼ(z) = ℓ(z εⱼ)`.
* `derivative_eq_sum`: `f' = Σᵢ Xⁱ · divX^[i+1] f` (the Horner polynomials sum to `f'`).
* **`trace_eq_ell`**: `Tr_{A/B}(z) = ℓ(f'(r) z)` for `A = B[X]/(f)`, `f` monic, over **any**
  commutative ring `B`; i.e. `ℓ = Tr(·/f'(r))` (Euler).
* **`MonoData.theta_trace`**: `Θ(∂F₁(r₁) z) = x^{-mn} Tr_{A₀₁/R[y^±]}(z)`: MG1's `theta` is
  the trace-dual generator `Tr(·/∂F₁)` twisted by `x^{-mn}`.

**General.** Not formalized: `ρ₀(∂F₀(r₀)) = x^{mn} ∂F₁(r₁)` (which would restate `theta` as
`Tr(·/∂F₀)` literally); it needs `F₀(x, xᵐY) = x^{m(n+1)} F₁(Y)` as polynomials, which
`MonoData` does not record.
-/

noncomputable section
open Polynomial
universe u

namespace ArithCoh.Deligne.Mgc

variable {B : Type u} [CommRing B] {f : B[X]} (hf : f.Monic) {n : ℕ} (hd : f.natDegree = n + 1)

/-- **Euler's dual basis computes coordinates**: `coordⱼ(z) = ℓ(z εⱼ)`. -/
theorem repr_eq_ell_mul_eps (z : AdjoinRoot f) (j : Fin (n + 1)) :
    (pb hf hd).repr z j = ell hf hd (z * eps j) := by
  conv_rhs => rw [← (pb hf hd).sum_repr z]
  simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, pb_apply, ell_pow_mul_eps,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']; simp

include hd in
/-- `f' = Σᵢ Xⁱ (divX^[i+1] f)` (the Horner polynomials sum to the derivative). -/
theorem derivative_eq_sum :
    derivative f = ∑ i : Fin (n + 1), X ^ (i : ℕ) * Polynomial.divX^[(i : ℕ) + 1] f := by
  ext m
  rw [coeff_derivative, finset_sum_coeff]
  simp_rw [coeff_X_pow_mul', coeff_divX_iter]
  have h : ∀ i : Fin (n + 1), (if (i : ℕ) ≤ m then f.coeff (m - i + (i + 1)) else 0) =
      if (i : ℕ) ≤ m then f.coeff (m + 1) else 0 := fun i => by
    split_ifs with hi
    · congr 1; omega
    · rfl
  simp_rw [h]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  by_cases hm : m ≤ n
  · have hc : (Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) ≤ m).card = m + 1 := by
      rw [show (Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) ≤ m) =
        (Finset.range (m + 1)).attachFin (fun k hk => by simp at hk; omega) by
          ext i; simp, Finset.card_attachFin, Finset.card_range]
    rw [hc, mul_comm]; push_cast; ring
  · rw [coeff_f_gt hd (m + 1) (by omega), zero_mul, mul_zero]

/-- **Euler's trace formula**: `Tr_{A/B}(z) = ℓ(f'(r) z)`, i.e. `ℓ = Tr(·/f'(r))`. -/
theorem trace_eq_ell (z : AdjoinRoot f) :
    Algebra.trace B (AdjoinRoot f) z =
      ell hf hd (AdjoinRoot.mk f (derivative f) * z) := by
  classical
  rw [Algebra.trace_eq_matrix_trace (pb hf hd), Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, repr_eq_ell_mul_eps, pb_apply]
  rw [derivative_eq_sum hd, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show AdjoinRoot.mk f (X ^ (i : ℕ) * Polynomial.divX^[(i : ℕ) + 1] f) =
      AdjoinRoot.root f ^ (i : ℕ) * eps i by
    rw [eps, RingHom.map_mul, RingHom.map_pow, AdjoinRoot.mk_X]]
  congr 1; ring

/-- **`Θ` is the trace dual generator on the overlap**: `Θ(∂F₁(r₁) · z) = x^{-mn} Tr(z)`, the
trace of `A₀₁` over `R[y^±]` read in `x = y⁻¹`; i.e. `Θ = x^{-mn} Tr(·/∂F₁) = Tr(·/∂F₀)`. -/
theorem MonoData.theta_trace {R : Type u} [CommRing R] (D : MonoData R) (z : D.A01) :
    D.theta (AdjoinRoot.mk (ovP D.F1) (derivative (ovP D.F1)) * z) =
      LaurentPolynomial.T (-((D.m : ℤ) * D.n)) *
        LaurentPolynomial.invert (Algebra.trace (LaurentPolynomial R) D.A01 z) := by
  rw [MonoData.theta_apply, trace_eq_ell D.hF01 D.hd01]

end ArithCoh.Deligne.Mgc
