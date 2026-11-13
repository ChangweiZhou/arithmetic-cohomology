import FaltingsImageRowBaseChange
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! SOURCE ONLY / UNCOMPILED. Two small receivers for the existing original
frame matrices: precomposition and diagonal multiplication. They introduce
no metric, support map, or isometry assumption. -/
noncomputable section
set_option autoImplicit false
open Module ArithCoh.SerreLambda
open scoped Classical BigOperators
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Ordinary determinant change of coordinates for the literal composite
linear map. The actual support naturality is applied by the caller. -/
theorem actualRRFrameDeterminant_precompose
    {V W Z : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
    {n : ℕ} (bV : Basis (Fin n) ℂ V) (bW : Basis (Fin n) ℂ W)
    (bZ : Basis (Fin n) ℂ Z) (e : V ≃ₗ[ℂ] W) (l : W →ₗ[ℂ] Z) :
    ‖(LinearMap.toMatrix bV bZ (l.comp e.toLinearMap)).det‖ =
      ‖determinantScalar bV bW e‖ * ‖(LinearMap.toMatrix bW bZ l).det‖ := by
  have hd : (LinearMap.toMatrix bV bW e.toLinearMap).det =
      determinantScalar bV bW e := by
    rw [determinantScalar, Basis.det_apply]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, Basis.toMatrix_apply]
    rfl
  rw [LinearMap.toMatrix_comp bV bW bZ l e.toLinearMap, Matrix.det_mul, norm_mul, hd, mul_comm]

/-- Product of pointwise scalar factors in the SAME finite support order. -/
theorem actualRRFrameDeterminant_diagonal {n : ℕ}
    (m : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(Matrix.diagonal m * B).det‖ =
      (∏ i, ‖m i‖) * ‖B.det‖ := by
  rw [Matrix.det_mul, norm_mul, Matrix.det_diagonal, norm_prod]

end ArithCoh.Faltings.RiemannRochConstruction
