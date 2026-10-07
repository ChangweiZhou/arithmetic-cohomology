import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Basis

set_option autoImplicit false

namespace ArithCoh.Parshin.PrymGramMetricAdapter

open scoped InnerProductSpace ComplexConjugate ComplexOrder

variable {V ι κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The Gram matrix is produced by the actual inner product on the chosen basis. -/
theorem basisGram_posDef [Finite ι] (b : Module.Basis ι ℂ V) :
    (Matrix.gram ℂ b).PosDef :=
  Matrix.posDef_gram_of_linearIndependent b.linearIndependent

/-- An actual complex basis has strictly positive real Gram determinant. -/
theorem basisGram_det_re_pos [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ V) :
    0 < (Matrix.gram ℂ b).det.re := by
  exact (RCLike.pos_iff.mp (basisGram_posDef b).det_pos).1

/-- Columns of `U` are the coordinates of the new vectors in the original basis. -/
noncomputable def transformedBasisFamily [Fintype ι]
    (b : Module.Basis ι ℂ V) (U : Matrix ι κ ℂ) (i : κ) : V :=
  ∑ j, U j i • b j

/-- Expanding actual inner products gives the conjugate-transpose Gram law. -/
theorem basisGram_conjTranspose [Fintype ι]
    (b : Module.Basis ι ℂ V) (U : Matrix ι κ ℂ) :
    Matrix.gram ℂ (transformedBasisFamily b U) =
      U.conjTranspose * Matrix.gram ℂ b * U := by
  ext i j
  simp only [Matrix.gram_apply, transformedBasisFamily, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro c hc
  simp only [starRingEnd_apply]
  ring

/-- The Gram law for actual vectors expressed in the coordinates of an actual basis. -/
theorem basisGram_toMatrix [Fintype ι]
    (b : Module.Basis ι ℂ V) (v : κ → V) :
    Matrix.gram ℂ v =
      (b.toMatrix v).conjTranspose * Matrix.gram ℂ b * b.toMatrix v := by
  have hv : transformedBasisFamily b (b.toMatrix v) = v := by
    funext i
    exact b.sum_toMatrix_smul_self v i
  simpa only [hv] using basisGram_conjTranspose b (b.toMatrix v)

/-- In particular, changing actual bases obeys the same coordinate convention. -/
theorem basisGram_changeBasis [Fintype ι]
    (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ V) :
    Matrix.gram ℂ c =
      (b.toMatrix c).conjTranspose * Matrix.gram ℂ b * b.toMatrix c :=
  basisGram_toMatrix b c

/-- In degree one the singleton Gram determinant is the squared ambient norm. -/
theorem singletonGram_det_re_eq_norm_sq (v : V) :
    (Matrix.gram ℂ (fun _ : Fin 1 => v)).det.re = ‖v‖ ^ 2 := by
  rw [Matrix.det_fin_one, Matrix.gram_apply]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) v

/-- The singleton trace has the same actual inner-product value. -/
theorem singletonGram_trace_re_eq_norm_sq (v : V) :
    (Matrix.gram ℂ (fun _ : Fin 1 => v)).trace.re = ‖v‖ ^ 2 := by
  rw [Matrix.trace_fin_one, Matrix.gram_apply]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) v

end ArithCoh.Parshin.PrymGramMetricAdapter
