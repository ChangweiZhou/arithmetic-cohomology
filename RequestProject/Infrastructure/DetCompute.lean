import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Computing `Basis.det` of small families

General infrastructure: if a family `v` is given by explicit coordinates in a basis `b` with two
(resp. three) elements, then `b.det v` is the explicit 2×2 (resp. 3×3) determinant.
-/

noncomputable section

open Module

namespace ArithCoh.Infrastructure

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

lemma repr_two (b : Basis ι R M) (e : ι ≃ Fin 2) (a c : R) (i : Fin 2) :
    b.repr (a • b (e.symm 0) + c • b (e.symm 1)) (e.symm i) = ![a, c] i := by
  fin_cases i <;> simp [Finsupp.single_apply, e.symm.injective.eq_iff]

theorem det_two_of (b : Basis ι R M) (e : ι ≃ Fin 2) (v : ι → M) (a c a' c' : R)
    (h0 : v (e.symm 0) = a • b (e.symm 0) + c • b (e.symm 1))
    (h1 : v (e.symm 1) = a' • b (e.symm 0) + c' • b (e.symm 1)) :
    b.det v = a * c' - a' * c := by
  rw [Basis.det_apply, ← Matrix.det_reindex_self e, Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Basis.toMatrix_apply, h0, h1,
    repr_two]
  simp

lemma repr_three (b : Basis ι R M) (e : ι ≃ Fin 3) (a c d : R) (i : Fin 3) :
    b.repr (a • b (e.symm 0) + c • b (e.symm 1) + d • b (e.symm 2)) (e.symm i) = ![a, c, d] i := by
  fin_cases i <;> simp [Finsupp.single_apply, e.symm.injective.eq_iff]

theorem det_three_of (b : Basis ι R M) (e : ι ≃ Fin 3) (v : ι → M)
    (a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : R)
    (h0 : v (e.symm 0) = a₀ • b (e.symm 0) + a₁ • b (e.symm 1) + a₂ • b (e.symm 2))
    (h1 : v (e.symm 1) = b₀ • b (e.symm 0) + b₁ • b (e.symm 1) + b₂ • b (e.symm 2))
    (h2 : v (e.symm 2) = c₀ • b (e.symm 0) + c₁ • b (e.symm 1) + c₂ • b (e.symm 2)) :
    b.det v = Matrix.det !![a₀, b₀, c₀; a₁, b₁, c₁; a₂, b₂, c₂] := by
  rw [Basis.det_apply, ← Matrix.det_reindex_self e]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Basis.toMatrix_apply, h0, h1, h2, repr_three]

end ArithCoh.Infrastructure
