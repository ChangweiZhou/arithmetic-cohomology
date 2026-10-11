module

public import RequestProject.FiniteHermitian.DeterminantMap

/-! The exact degree-zero homothety factor on the tensor/dual determinant.
The map is the existing exterior/tensor/dual map. Its norm factor is proved
by multilinearity and the existing isometric determinant transport theorem.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace ArithCoh.FiniteHermitian

section Algebra

variable {V W V1 W1 : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V1] [Module ℂ V1] [AddCommGroup W1] [Module ℂ W1]

theorem exteriorMapEquiv_eq_smul_of_pointwise (n : ℕ)
    (e u : V ≃ₗ[ℂ] W) (a : ℂ) (h : ∀ x, e x = a • u x)
    (x : ⋀[ℂ]^n V) :
    exteriorMapEquiv n e x = a ^ n • exteriorMapEquiv n u x := by
  have he : (exteriorMapEquiv n e).toLinearMap =
      a ^ n • (exteriorMapEquiv n u).toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change exteriorMapEquiv n e (exteriorPower.ιMulti ℂ n v) =
      a ^ n • exteriorMapEquiv n u (exteriorPower.ιMulti ℂ n v)
    rw [exteriorMapEquiv_apply_wedge, exteriorMapEquiv_apply_wedge]
    simp_rw [h]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (exteriorPower.ιMulti ℂ n).toMultilinearMap.map_smul_univ
        (fun _ : Fin n => a) (fun i => u (v i))
  exact congrArg (fun f : (⋀[ℂ]^n V) →ₗ[ℂ] (⋀[ℂ]^n W) => f x) he

/-- Only the degree-zero exterior factor is scaled. The degree-one dual map
is retained exactly as in the existing determinant-line transport. -/
theorem detLineMap_eq_smul_of_degreeZero {n m : ℕ}
    (e0 u0 : V ≃ₗ[ℂ] W) (e1 : V1 ≃ₗ[ℂ] W1)
    (a : ℂ) (h : ∀ x, e0 x = a • u0 x) (t : DetLine n m V V1) :
    detLineMap e0 e1 t = a ^ n • detLineMap u0 e1 t := by
  have he : (detLineMap (n := n) (m := m) e0 e1).toLinearMap =
      a ^ n • (detLineMap (n := n) (m := m) u0 e1).toLinearMap := by
    apply TensorProduct.ext'
    intro x φ
    change detLineMap e0 e1 (x ⊗ₜ[ℂ] φ) =
      a ^ n • detLineMap u0 e1 (x ⊗ₜ[ℂ] φ)
    rw [detLineMap_apply_tmul, detLineMap_apply_tmul,
      exteriorMapEquiv_eq_smul_of_pointwise n e0 u0 a h x]
    exact (TensorProduct.smul_tmul' _ _ _).symm
  exact congrArg (fun f : DetLine n m V V1 →ₗ[ℂ] DetLine n m W W1 => f t) he

end Algebra

section Hermitian

variable {n m : ℕ} {V0 V1 W0 W1 : Type*}
  [NormedAddCommGroup V0] [InnerProductSpace ℂ V0]
  [NormedAddCommGroup V1] [InnerProductSpace ℂ V1]
  [NormedAddCommGroup W0] [InnerProductSpace ℂ W0]
  [NormedAddCommGroup W1] [InnerProductSpace ℂ W1]

/-- A proved degree-zero homothety and degree-one isometry give the exact
power factor on the genuine two-term determinant norm. -/
theorem detLineNorm_detLineMap_homothety
    (b : OrthonormalBasis (Fin n) ℂ V0) (c : OrthonormalBasis (Fin m) ℂ V1)
    (b' : OrthonormalBasis (Fin n) ℂ W0) (c' : OrthonormalBasis (Fin m) ℂ W1)
    (e0 : V0 ≃ₗ[ℂ] W0) (u0 : V0 ≃ₗᵢ[ℂ] W0) (u1 : V1 ≃ₗᵢ[ℂ] W1)
    (a : ℂ) (h : ∀ x, e0 x = a • u0 x) (t : DetLine n m V0 V1) :
    detLineNorm b' c' (detLineMap e0 u1.toLinearEquiv t) =
      ‖a‖ ^ n * detLineNorm b c t := by
  rw [detLineMap_eq_smul_of_degreeZero e0 u0.toLinearEquiv u1.toLinearEquiv a h,
    detLineNorm_smul, norm_pow,
    detLineNorm_detLineMap_basis_independent b c b' c' u0 u1]

end Hermitian

end ArithCoh.FiniteHermitian
