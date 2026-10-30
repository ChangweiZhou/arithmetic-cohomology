import RequestProject.Deligne.MonogenicTrace

/-!
# The polynomial identity of a monogenic cover; `Θ = Tr(·/∂F₀)` literally (worker D, MG4)

For `D : MonoData R` (any commutative ring):
* `coeff_comp_C_mul_X`: `(p ∘ (aX))ₖ = aᵏ pₖ`.
* `subst p = p(y⁻¹, y^{-m} Y)`; `rho0_mk`: `ρ₀(p(r₀)) = (subst p)(r₁)`.
* **`subst_F0`**: `F₀(y⁻¹, y^{-m}Y) = y^{-m(n+1)} F₁(Y)` over `R[y^±]`, i.e.
  `F₀(x, xᵐY) = x^{m(n+1)} F₁(Y)`. **Derived** from `hrel` (no new field in `MonoData`): the
  difference has degree `≤ n` (both monic) and vanishes at `r₁`, so it is `0` by `pb_repr_mk`.
* `rho0_derivative`: `ρ₀(∂F₀(r₀)) = x^{mn} ∂F₁(r₁)` (chain rule on `subst_F0`).
* **`theta_trace0`**: `Θ(ρ₀(∂F₀(r₀)) · z) = Tr_{A₀₁/R[x^±]}(z)`: `Θ = Tr(·/∂F₀)` literally.

**General.**
-/

noncomputable section
open Polynomial
universe u

namespace ArithCoh.Deligne.Mgc

theorem coeff_comp_C_mul_X {B : Type u} [CommRing B] (p : B[X]) (a : B) (k : ℕ) :
    (p.comp (C a * X)).coeff k = a ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc,
      ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · rw [mul_zero]

namespace MonoData

variable {R : Type u} [CommRing R] (D : MonoData R)

/-- `x ↦ y⁻¹` on coefficients. -/
def phi0 : R[X] →+* LaurentPolynomial R :=
  ((LaurentPolynomial.invert : LaurentPolynomial R ≃ₐ[R] LaurentPolynomial R).toRingEquiv.toRingHom).comp
    Polynomial.toLaurent

/-- `p(x, r₀) ↦ p(y⁻¹, y^{-m} Y)` over `R[y^±]`. -/
def subst (p : R[X][X]) : (LaurentPolynomial R)[X] :=
  (p.map (phi0 (R := R))).comp (C (LaurentPolynomial.T (-(D.m : ℤ))) * X)

/-- `ρ₀(p(r₀)) = (subst p)(r₁)`. -/
theorem rho0_mk (p : R[X][X]) :
    D.rho0 (AdjoinRoot.mk D.F0 p) = AdjoinRoot.mk (ovP D.F1) (D.subst p) := by
  have hb : D.base0 = (AdjoinRoot.of (ovP D.F1)).comp (phi0 (R := R)) :=
    RingHom.ext fun q => D.base0_eq q
  rw [show D.rho0 (AdjoinRoot.mk D.F0 p) = p.eval₂ D.base0 (AdjoinRoot.root (ovP D.F1) *
      AdjoinRoot.of (ovP D.F1) (LaurentPolynomial.T (-(D.m : ℤ)))) from
    AdjoinRoot.lift_mk (h := D.hrel) p, subst, ← AdjoinRoot.aeval_eq, aeval_def, eval₂_comp, eval₂_map,
    AdjoinRoot.algebraMap_eq, ← hb]
  congr 1
  simp only [eval₂_mul, eval₂_C, eval₂_X]
  ring

/-- **The polynomial identity** `F₀(y⁻¹, y^{-m} Y) = y^{-m(n+1)} F₁(Y)` over `R[y^±]`, derived
from `hrel`: the difference has degree `≤ n` and vanishes at `r₁`. -/
theorem subst_F0 : D.subst D.F0 =
    C (LaurentPolynomial.T (-((D.m : ℤ) * (D.n + 1 : ℕ)))) * ovP D.F1 := by
  set P := D.subst D.F0 - C (LaurentPolynomial.T (-((D.m : ℤ) * (D.n + 1 : ℕ)))) * ovP D.F1
  have hmk : AdjoinRoot.mk (ovP D.F1) P = 0 := by
    rw [map_sub, ← rho0_mk, AdjoinRoot.mk_self, map_zero, map_mul, AdjoinRoot.mk_self, mul_zero,
      sub_zero]
  have hc : ∀ k, D.n + 1 ≤ k → P.coeff k = 0 := by
    intro k hk
    rw [coeff_sub, subst, coeff_comp_C_mul_X, coeff_map, coeff_C_mul, ovP, coeff_map]
    rcases Nat.lt_or_ge (D.n + 1) k with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [D.hd0]; exact h),
        coeff_eq_zero_of_natDegree_lt (p := D.F1) (by rw [D.hd1]; exact h)]
      simp
    · obtain rfl : k = D.n + 1 := le_antisymm h hk
      rw [← D.hd0, D.hF0.coeff_natDegree, D.hd0, ← D.hd1, D.hF1.coeff_natDegree, map_one,
        map_one, mul_one, mul_one, LaurentPolynomial.T_pow, D.hd1]
      rw [sub_eq_zero]; congr 1; push_cast; ring
  have h0 : P = 0 := by
    refine Polynomial.ext fun k => ?_
    rw [coeff_zero]
    rcases Nat.lt_or_ge k (D.n + 1) with h | h
    · have := pb_repr_mk D.hF01 D.hd01 P hc ⟨k, h⟩
      rw [hmk, map_zero, Finsupp.zero_apply] at this
      exact this.symm
    · exact hc k h
  exact sub_eq_zero.mp h0


theorem derivative_subst (p : R[X][X]) :
    derivative (D.subst p) = C (LaurentPolynomial.T (-(D.m : ℤ))) * D.subst (derivative p) := by
  rw [subst, subst, derivative_comp, derivative_map, derivative_C_mul_X]

/-- **`∂F₀ = x^{mn} ∂F₁` on the overlap**: `ρ₀(∂F₀(r₀)) = y^{-mn} ∂F₁(r₁)`. -/
theorem rho0_derivative :
    D.rho0 (AdjoinRoot.mk D.F0 (derivative D.F0)) =
      AdjoinRoot.of (ovP D.F1) (LaurentPolynomial.T (-((D.m : ℤ) * D.n))) *
        AdjoinRoot.mk (ovP D.F1) (derivative (ovP D.F1)) := by
  have h := congrArg (fun q => C (LaurentPolynomial.T (D.m : ℤ)) * derivative q) D.subst_F0
  simp only [derivative_subst, derivative_mul, derivative_C, zero_mul, zero_add, ← mul_assoc,
    ← C_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, C_1,
    one_mul] at h
  rw [rho0_mk, h, map_mul, ← AdjoinRoot.algebraMap_eq, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  congr 3; push_cast; ring

/-- **`Θ = Tr(·/∂F₀)` literally**: `Θ(ρ₀(∂F₀(r₀)) · z) = Tr_{A₀₁/R[y^±]}(z)` read in `x = y⁻¹`. -/
theorem theta_trace0 (z : D.A01) :
    D.theta (D.rho0 (AdjoinRoot.mk D.F0 (derivative D.F0)) * z) =
      LaurentPolynomial.invert (Algebra.trace (LaurentPolynomial R) D.A01 z) := by
  rw [rho0_derivative, mul_assoc, theta_apply, ell_of_mul, map_mul, LaurentPolynomial.invert_T,
    ← mul_assoc, ← LaurentPolynomial.T_add, neg_neg, neg_add_cancel, LaurentPolynomial.T_zero,
    one_mul, ← trace_eq_ell]

end MonoData

end ArithCoh.Deligne.Mgc
