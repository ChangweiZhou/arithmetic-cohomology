module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Tactic.Abel

/-!
# Actual unipotence of a tensor-square transvection

A square-zero increment on a module induces a cube-zero increment on its
tensor square. This is proved on actual tensors and supports the
determinant-character calculation for symmetric/antisymmetric kernels.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.TensorUnipotence

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def tensorSquareIncrement (N : V →ₗ[R] V) : V ⊗[R] V →ₗ[R] V ⊗[R] V :=
  TensorProduct.map (LinearMap.id + N) (LinearMap.id + N) - LinearMap.id

theorem tensorSquareIncrement_tmul (N : V →ₗ[R] V) (x y : V) :
    tensorSquareIncrement N (x ⊗ₜ[R] y) =
      (N x ⊗ₜ[R] y) + (x ⊗ₜ[R] N y) + (N x ⊗ₜ[R] N y) := by
  simp only [tensorSquareIncrement, LinearMap.sub_apply, TensorProduct.map_tmul,
    LinearMap.add_apply, LinearMap.id_apply, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

theorem tensorSquareIncrement_squared_tmul (N : V →ₗ[R] V)
    (hN : ∀ x, N (N x) = 0) (x y : V) :
    tensorSquareIncrement N (tensorSquareIncrement N (x ⊗ₜ[R] y)) =
      (N x ⊗ₜ[R] N y) + (N x ⊗ₜ[R] N y) := by
  simp only [tensorSquareIncrement_tmul, map_add, hN,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero]

/-- The cube-zero identity is an equality of the actual tensor endomorphisms. -/
theorem tensorSquareIncrement_cubed (N : V →ₗ[R] V)
    (hN : ∀ x, N (N x) = 0) :
    (tensorSquareIncrement N).comp
      ((tensorSquareIncrement N).comp (tensorSquareIncrement N)) = 0 := by
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    change tensorSquareIncrement N (tensorSquareIncrement N
      (tensorSquareIncrement N (x ⊗ₜ[R] y))) = 0
    rw [tensorSquareIncrement_squared_tmul N hN]
    simp only [map_add,
      tensorSquareIncrement_tmul, hN, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      zero_add, add_zero, LinearMap.zero_apply]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

theorem tensorSquareIncrement_isNilpotent (N : V →ₗ[R] V)
    (hN : ∀ x, N (N x) = 0) : IsNilpotent (tensorSquareIncrement N) := by
  refine ⟨3, ?_⟩
  have hp : (tensorSquareIncrement N) ^ 3 = (tensorSquareIncrement N).comp
      ((tensorSquareIncrement N).comp (tensorSquareIncrement N)) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two]
    rfl
  rw [hp]
  exact tensorSquareIncrement_cubed N hN

end ArithCoh.Mumford.TensorUnipotence
