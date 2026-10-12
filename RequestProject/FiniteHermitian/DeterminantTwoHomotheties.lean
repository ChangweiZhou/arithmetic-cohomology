module

public import RequestProject.FiniteHermitian.DeterminantHomothety

/-! Exact transport of the tensor/dual determinant norm when both cohomology
spaces undergo proved homotheties. The inverse factor in degree one is derived
from the literal inverse exterior map, rather than stipulated as a norm law. -/

@[expose] public noncomputable section

open scoped TensorProduct

namespace ArithCoh.FiniteHermitian

section Algebra

variable {V0 V1 W0 W1 : Type*}
  [AddCommGroup V0] [Module ℂ V0] [AddCommGroup W0] [Module ℂ W0]
  [AddCommGroup V1] [Module ℂ V1] [AddCommGroup W1] [Module ℂ W1]

private theorem inverse_homothety (e u : V1 ≃ₗ[ℂ] W1)
    (a : ℂ) (ha : a ≠ 0) (h : ∀ x, e x = a • u x) (y : W1) :
    e.symm y = a⁻¹ • u.symm y := by
  apply e.injective
  simp only [e.apply_symm_apply, map_smul, h, u.apply_symm_apply,
    smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- Both exterior factors are transported by the existing determinant map;
the degree-one factor contributes the inverse scalar power. -/
theorem detLineMap_eq_smul_of_twoHomotheties {n m : ℕ}
    (e0 u0 : V0 ≃ₗ[ℂ] W0) (e1 u1 : V1 ≃ₗ[ℂ] W1)
    (a b : ℂ) (hb : b ≠ 0)
    (h0 : ∀ x, e0 x = a • u0 x) (h1 : ∀ x, e1 x = b • u1 x)
    (t : DetLine n m V0 V1) :
    detLineMap e0 e1 t = (a ^ n * (b⁻¹) ^ m) • detLineMap u0 u1 t := by
  have he : (detLineMap (n := n) (m := m) e0 e1).toLinearMap =
      (a ^ n * (b⁻¹) ^ m) • (detLineMap (n := n) (m := m) u0 u1).toLinearMap := by
    apply TensorProduct.ext'
    intro x φ
    change detLineMap e0 e1 (x ⊗ₜ[ℂ] φ) =
      (a ^ n * (b⁻¹) ^ m) • detLineMap u0 u1 (x ⊗ₜ[ℂ] φ)
    have hdual : φ.comp (exteriorMapEquiv m e1).symm.toLinearMap =
        (b⁻¹) ^ m • (φ.comp (exteriorMapEquiv m u1).symm.toLinearMap) := by
      apply LinearMap.ext
      intro y
      change φ (exteriorMapEquiv m e1.symm y) =
        (b⁻¹) ^ m • φ (exteriorMapEquiv m u1.symm y)
      rw [exteriorMapEquiv_eq_smul_of_pointwise m e1.symm u1.symm b⁻¹
        (inverse_homothety e1 u1 b hb h1) y, map_smul]
    rw [detLineMap_apply_tmul, detLineMap_apply_tmul,
      exteriorMapEquiv_eq_smul_of_pointwise n e0 u0 a h0 x, hdual]
    exact TensorProduct.smul_tmul_smul _ _ _ _
  exact congrArg (fun f : DetLine n m V0 V1 →ₗ[ℂ] DetLine n m W0 W1 => f t) he

end Algebra

section Hermitian

variable {n m : ℕ} {V0 V1 W0 W1 : Type*}
  [NormedAddCommGroup V0] [InnerProductSpace ℂ V0]
  [NormedAddCommGroup V1] [InnerProductSpace ℂ V1]
  [NormedAddCommGroup W0] [InnerProductSpace ℂ W0]
  [NormedAddCommGroup W1] [InnerProductSpace ℂ W1]

/-- The genuine determinant norm acquires the positive factor
norm(a)^n / norm(b)^m under two proved cohomology homotheties. -/
theorem detLineNorm_detLineMap_twoHomotheties
    (b0 : OrthonormalBasis (Fin n) ℂ V0) (b1 : OrthonormalBasis (Fin m) ℂ V1)
    (c0 : OrthonormalBasis (Fin n) ℂ W0) (c1 : OrthonormalBasis (Fin m) ℂ W1)
    (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1)
    (u0 : V0 ≃ₗᵢ[ℂ] W0) (u1 : V1 ≃ₗᵢ[ℂ] W1)
    (a b : ℂ) (hb : b ≠ 0)
    (h0 : ∀ x, e0 x = a • u0 x) (h1 : ∀ x, e1 x = b • u1 x)
    (t : DetLine n m V0 V1) :
    detLineNorm c0 c1 (detLineMap e0 e1 t) =
      (‖a‖ ^ n / ‖b‖ ^ m) * detLineNorm b0 b1 t := by
  rw [detLineMap_eq_smul_of_twoHomotheties e0 u0.toLinearEquiv
    e1 u1.toLinearEquiv a b hb h0 h1, detLineNorm_smul,
    norm_mul, norm_pow, norm_pow, norm_inv,
    detLineNorm_detLineMap_basis_independent b0 b1 c0 c1 u0 u1]
  simp only [inv_pow, div_eq_mul_inv]

end Hermitian

end ArithCoh.FiniteHermitian
