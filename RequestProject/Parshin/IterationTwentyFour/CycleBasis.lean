import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Intrinsic Gram determinant under an actual unimodular cycle-basis change.
No geometric lattice identification is encoded as a hypothesis of this object. -/
set_option autoImplicit false
noncomputable section
open scoped Matrix
namespace ArithCoh.Parshin.IterationTwentyFour
variable {R E : Type*} [Fintype R] [DecidableEq R] [Fintype E] [DecidableEq E]

def weightedCycleGram (B : Matrix R E ℝ) (l : E → ℝ) : Matrix R R ℝ :=
  B * Matrix.diagonal l * Bᵀ

theorem weightedCycleGram_change (U : Matrix R R ℝ) (B : Matrix R E ℝ) (l : E → ℝ) :
    weightedCycleGram (U*B) l = U * weightedCycleGram B l * Uᵀ := by
  simp [weightedCycleGram, Matrix.transpose_mul, Matrix.mul_assoc]

theorem weightedCycleGram_det_change (U : Matrix R R ℝ) (B : Matrix R E ℝ) (l : E → ℝ) :
    (weightedCycleGram (U*B) l).det = U.det^2 * (weightedCycleGram B l).det := by
  rw [weightedCycleGram_change, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem weightedCycleGram_unimodular (U : Matrix R R ℝ) (B : Matrix R E ℝ) (l : E → ℝ)
    (hU : U.det=1 ∨ U.det= -1) :
    (weightedCycleGram (U*B) l).det = (weightedCycleGram B l).det := by
  rw [weightedCycleGram_det_change]
  rcases hU with hU | hU <;> rw [hU] <;> ring

end ArithCoh.Parshin.IterationTwentyFour
